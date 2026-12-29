//! Declarative formula parser, evaluator, smooth penalty compiler, and
//! [`Constraint`] adapter over all graph properties in `crate::registry`.
//!
//! Pure Rust `std`, zero external crates.

use crate::adaptive::Constraint;
use crate::bits::Bits;
use crate::cat::structure::{Kind, Structure};
use crate::facts::{Facts, Watched};
use crate::graph::Graph;
use crate::cat::resolve_for;
use crate::registry::{eval_bool, eval_num, PropertyKind};
use crate::schema::Certificate;

/// Numeric expression AST over float/int literals and numeric property names.
#[derive(Clone, Debug, PartialEq)]
pub enum NumExpr {
    Lit(f64),
    Prop(String),
    Neg(Box<NumExpr>),
    Add(Box<NumExpr>, Box<NumExpr>),
    Sub(Box<NumExpr>, Box<NumExpr>),
    Mul(Box<NumExpr>, Box<NumExpr>),
    Div(Box<NumExpr>, Box<NumExpr>),
    Mod(Box<NumExpr>, Box<NumExpr>),
    Pow(Box<NumExpr>, Box<NumExpr>),
    Call(Func, Vec<NumExpr>),
}

/// Built-in numeric function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Func {
    Abs,
    Min,
    Max,
    Sqrt,
    Floor,
    Ceil,
    Round,
    Log,
    Ln,
    Pow,
}

impl Func {
    /// Name, function, and accepted number of arguments.
    pub(crate) const TABLE: [(&'static str, Func, usize, usize); 10] = [
        ("abs", Func::Abs, 1, 1),
        ("min", Func::Min, 1, usize::MAX),
        ("max", Func::Max, 1, usize::MAX),
        ("sqrt", Func::Sqrt, 1, 1),
        ("floor", Func::Floor, 1, 1),
        ("ceil", Func::Ceil, 1, 1),
        ("round", Func::Round, 1, 1),
        ("log", Func::Log, 1, 2),
        ("ln", Func::Ln, 1, 1),
        ("pow", Func::Pow, 2, 2),
    ];

    fn name(self) -> &'static str {
        Self::TABLE.iter().find(|row| row.1 == self).map_or("", |row| row.0)
    }

    /// Apply to already evaluated arguments. Returns `None` outside the function's domain.
    fn apply(self, args: &[f64]) -> Option<f64> {
        if args.iter().any(|x| x.is_nan()) {
            return None;
        }
        let x = args[0];
        let y = match self {
            Func::Abs => x.abs(),
            Func::Min => args.iter().copied().fold(f64::INFINITY, f64::min),
            Func::Max => args.iter().copied().fold(f64::NEG_INFINITY, f64::max),
            Func::Sqrt => x.sqrt(),
            Func::Floor => x.floor(),
            Func::Ceil => x.ceil(),
            // Halves round up.
            Func::Round => (x + 0.5).floor(),
            Func::Log | Func::Ln if x <= 0.0 => return None,
            Func::Ln => x.ln(),
            Func::Log => match args.get(1) {
                None => x.log10(),
                Some(&base) if base <= 0.0 || base == 1.0 => return None,
                Some(&base) => x.ln() / base.ln(),
            },
            Func::Pow => x.powf(args[1]),
        };
        (!y.is_nan()).then_some(y)
    }
}

/// Comparison operator between two numeric expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub(crate) fn symbol(self) -> &'static str {
        match self {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        }
    }

    pub(crate) fn negate(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Ne,
            CmpOp::Ne => CmpOp::Eq,
            CmpOp::Lt => CmpOp::Ge,
            CmpOp::Le => CmpOp::Gt,
            CmpOp::Gt => CmpOp::Le,
            CmpOp::Ge => CmpOp::Lt,
        }
    }
}

/// Shorthand names accepted in formulas, with the registered property each one means.
pub const ALIASES: [(&str, &str); 27] = [
    ("n", "order"),
    ("m", "size"),
    ("g", "girth"),
    ("d", "diameter"),
    ("delta", "min_degree"),
    ("Delta", "max_degree"),
    ("k", "vertex_connectivity"),
    ("diam", "diameter"),
    ("rad", "radius"),
    ("chi", "chromatic_number"),
    ("omega", "clique_number"),
    ("alpha", "independence_number"),
    ("num_vertices", "order"),
    ("num_edges", "size"),
    ("energy", "graph_energy"),
    ("lambda2", "algebraic_connectivity"),
    ("wiener", "wiener_index"),
    ("connected", "is_connected"),
    ("bipartite", "is_bipartite"),
    ("bridgeless", "is_bridgeless"),
    ("regular", "is_regular"),
    ("cubic", "is_cubic"),
    ("planar", "is_planar"),
    ("hamiltonian", "is_hamiltonian"),
    ("triangle_free", "is_triangle_free"),
    ("triangles", "num_triangles"),
    ("bridges", "num_bridges"),
];

/// Boolean formula AST combining boolean property atoms, numeric comparisons,
/// and logical connectives (`not` / `!`, `and` / `&&`, `or` / `||`).
#[derive(Clone, Debug, PartialEq)]
pub enum BoolExpr {
    Lit(bool),
    BoolProp(String),
    /// Both sides have the same truth value (`a == b`).
    Iff(Box<BoolExpr>, Box<BoolExpr>),
    Cmp {
        op: CmpOp,
        lhs: NumExpr,
        rhs: NumExpr,
    },
    Not(Box<BoolExpr>),
    And(Box<BoolExpr>, Box<BoolExpr>),
    Or(Box<BoolExpr>, Box<BoolExpr>),
}

impl NumExpr {
    /// Call `f` with the name of every property used.
    pub fn visit_properties(&self, f: &mut dyn FnMut(&str)) {
        match self {
            NumExpr::Lit(_) => {}
            NumExpr::Prop(name) => f(name),
            NumExpr::Neg(a) => a.visit_properties(f),
            NumExpr::Add(a, b)
            | NumExpr::Sub(a, b)
            | NumExpr::Mul(a, b)
            | NumExpr::Div(a, b)
            | NumExpr::Mod(a, b)
            | NumExpr::Pow(a, b) => {
                a.visit_properties(f);
                b.visit_properties(f);
            }
            NumExpr::Call(_, args) => args.iter().for_each(|a| a.visit_properties(f)),
        }
    }
}

impl BoolExpr {
    /// Call `f` with the name of every property used.
    pub fn visit_properties(&self, f: &mut dyn FnMut(&str)) {
        match self {
            BoolExpr::Lit(_) => {}
            BoolExpr::BoolProp(name) => f(name),
            BoolExpr::Cmp { lhs, rhs, .. } => {
                lhs.visit_properties(f);
                rhs.visit_properties(f);
            }
            BoolExpr::Not(a) => a.visit_properties(f),
            BoolExpr::Iff(a, b) | BoolExpr::And(a, b) | BoolExpr::Or(a, b) => {
                a.visit_properties(f);
                b.visit_properties(f);
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Num(f64),
    Bool(bool),
    Ident(String),
    Comma,
    Percent,
    Caret,
    And,
    Or,
    Not,
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Slash,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl std::fmt::Display for Token {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = match self {
            Token::Num(x) => return write!(f, "{x}"),
            Token::Bool(b) => return write!(f, "{b}"),
            Token::Ident(name) => name,
            Token::Comma => ",",
            Token::Percent => "%",
            Token::Caret => "^",
            Token::And => "&&",
            Token::Or => "||",
            Token::Not => "!",
            Token::LParen => "(",
            Token::RParen => ")",
            Token::Plus => "+",
            Token::Minus => "-",
            Token::Star => "*",
            Token::Slash => "/",
            Token::Eq => "==",
            Token::Ne => "!=",
            Token::Lt => "<",
            Token::Le => "<=",
            Token::Gt => ">",
            Token::Ge => ">=",
        };
        f.write_str(text)
    }
}

fn tokenize(input: &str) -> Result<Vec<Token>, String> {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let ch = bytes[i] as char;
        if ch.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match ch {
            '(' => {
                tokens.push(Token::LParen);
                i += 1;
            }
            ')' => {
                tokens.push(Token::RParen);
                i += 1;
            }
            '+' => {
                tokens.push(Token::Plus);
                i += 1;
            }
            '-' => {
                tokens.push(Token::Minus);
                i += 1;
            }
            '*' => {
                tokens.push(Token::Star);
                i += 1;
            }
            '/' => {
                tokens.push(Token::Slash);
                i += 1;
            }
            ',' => {
                tokens.push(Token::Comma);
                i += 1;
            }
            '%' => {
                tokens.push(Token::Percent);
                i += 1;
            }
            '^' => {
                tokens.push(Token::Caret);
                i += 1;
            }
            '&' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'&' {
                    tokens.push(Token::And);
                    i += 2;
                } else {
                    return Err(format!("unexpected '&' at byte {i}; did you mean '&&'?"));
                }
            }
            '|' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'|' {
                    tokens.push(Token::Or);
                    i += 2;
                } else {
                    return Err(format!("unexpected '|' at byte {i}; did you mean '||'?"));
                }
            }
            '!' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    tokens.push(Token::Ne);
                    i += 2;
                } else {
                    tokens.push(Token::Not);
                    i += 1;
                }
            }
            '=' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    tokens.push(Token::Eq);
                    i += 2;
                } else {
                    tokens.push(Token::Eq);
                    i += 1;
                }
            }
            '<' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    tokens.push(Token::Le);
                    i += 2;
                } else {
                    tokens.push(Token::Lt);
                    i += 1;
                }
            }
            '>' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'=' {
                    tokens.push(Token::Ge);
                    i += 2;
                } else {
                    tokens.push(Token::Gt);
                    i += 1;
                }
            }
            c if c.is_ascii_digit() || c == '.' => {
                let start = i;
                let mut seen_dot = false;
                while i < bytes.len() {
                    let b = bytes[i];
                    if b.is_ascii_digit() {
                        i += 1;
                    } else if b == b'.' && !seen_dot {
                        seen_dot = true;
                        i += 1;
                    } else {
                        break;
                    }
                }
                if matches!(bytes.get(i), Some(b'e' | b'E')) {
                    i += 1;
                    if matches!(bytes.get(i), Some(b'+' | b'-')) {
                        i += 1;
                    }
                    while bytes.get(i).is_some_and(u8::is_ascii_digit) {
                        i += 1;
                    }
                }
                let slice = &input[start..i];
                let val: f64 = slice
                    .parse()
                    .map_err(|_| format!("invalid number literal '{slice}' at byte {start}"))?;
                if !val.is_finite() {
                    return Err(format!("number literal '{slice}' at byte {start} is too large"));
                }
                tokens.push(Token::Num(val));
            }
            c if c.is_ascii_alphabetic() || c == '_' => {
                let start = i;
                i += 1;
                while i < bytes.len() {
                    let b = bytes[i] as char;
                    if b.is_ascii_alphanumeric() || b == '_' || b == '\'' {
                        i += 1;
                    } else {
                        break;
                    }
                }
                let ident = &input[start..i];
                if ident.eq_ignore_ascii_case("and") {
                    tokens.push(Token::And);
                } else if ident.eq_ignore_ascii_case("or") {
                    tokens.push(Token::Or);
                } else if ident.eq_ignore_ascii_case("not") {
                    tokens.push(Token::Not);
                } else if ident == "true" || ident == "false" {
                    tokens.push(Token::Bool(ident == "true"));
                } else {
                    tokens.push(Token::Ident(ident.to_string()));
                }
            }
            _ => {
                let ch = input[i..].chars().next().unwrap_or(ch);
                return Err(format!("unexpected character '{ch}' at byte {i}"));
            }
        }
    }

    Ok(tokens)
}

/// Parsed subexpression, typed as it is built so that mistakes are reported before any search.
#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Num(NumExpr),
    Bool(BoolExpr),
}

impl Expr {
    /// Call `f` with the name of every property used.
    pub fn visit_properties(&self, f: &mut dyn FnMut(&str)) {
        match self {
            Expr::Num(e) => e.visit_properties(f),
            Expr::Bool(e) => e.visit_properties(f),
        }
    }

    fn into_num(self) -> Result<NumExpr, String> {
        match self {
            Expr::Num(e) => Ok(e),
            Expr::Bool(e) => Err(format!(
                "'{}' is true or false and cannot be used as a number",
                format_bool_expr(&e)
            )),
        }
    }

    /// The condition, or why a bare number is not one.
    pub fn into_bool(self) -> Result<BoolExpr, String> {
        match self {
            Expr::Bool(e) => Ok(e),
            Expr::Num(e) => {
                let src = format_num_expr(&e);
                Err(format!(
                    "'{src}' is a number, not a condition; compare it with something, e.g. '{src} >= 1'"
                ))
            }
        }
    }
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    /// What the formula is about, which decides the properties it can use.
    kind: Kind,
    /// How deeply nested the current token is.
    depth: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn next(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos).cloned();
        self.pos += usize::from(tok.is_some());
        tok
    }

    /// Consume the next token if it is `tok`.
    fn eat(&mut self, tok: &Token) -> bool {
        let found = self.peek() == Some(tok);
        self.pos += usize::from(found);
        found
    }

    fn expect_rparen(&mut self) -> Result<(), String> {
        match self.next() {
            Some(Token::RParen) => Ok(()),
            Some(tok) => Err(format!("expected ')', found '{tok}'")),
            None => Err("unclosed '('".to_string()),
        }
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        while self.eat(&Token::Or) {
            let rhs = self.parse_and()?.into_bool()?;
            lhs = Expr::Bool(BoolExpr::Or(Box::new(lhs.into_bool()?), Box::new(rhs)));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_not()?;
        while self.eat(&Token::And) {
            let rhs = self.parse_not()?.into_bool()?;
            lhs = Expr::Bool(BoolExpr::And(Box::new(lhs.into_bool()?), Box::new(rhs)));
        }
        Ok(lhs)
    }

    /// Run `parse` one level deeper. Every nesting goes through here, so that no formula can
    /// overflow the stack.
    fn nested(&mut self, parse: fn(&mut Self) -> Result<Expr, String>) -> Result<Expr, String> {
        const DEEPEST: usize = 64;
        if self.depth == DEEPEST {
            return Err("the formula is nested too deeply".to_string());
        }
        self.depth += 1;
        let out = parse(self);
        self.depth -= 1;
        out
    }

    fn parse_not(&mut self) -> Result<Expr, String> {
        if self.eat(&Token::Not) {
            let inner = self.nested(Self::parse_not)?.into_bool()?;
            return Ok(Expr::Bool(BoolExpr::Not(Box::new(inner))));
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_sum()?;
        let op = match self.peek() {
            Some(Token::Eq) => CmpOp::Eq,
            Some(Token::Ne) => CmpOp::Ne,
            Some(Token::Lt) => CmpOp::Lt,
            Some(Token::Le) => CmpOp::Le,
            Some(Token::Gt) => CmpOp::Gt,
            Some(Token::Ge) => CmpOp::Ge,
            _ => return Ok(lhs),
        };
        self.next();
        let rhs = self.parse_sum()?;
        Ok(Expr::Bool(match (lhs, rhs) {
            (Expr::Bool(a), Expr::Bool(b)) => match op {
                CmpOp::Eq => bool_equality(a, b),
                CmpOp::Ne => negate(bool_equality(a, b)),
                _ => {
                    return Err(format!(
                        "'{}' is true or false; compare it only with == or !=",
                        format_bool_expr(&a)
                    ))
                }
            },
            (lhs, rhs) => BoolExpr::Cmp {
                op,
                lhs: lhs.into_num()?,
                rhs: rhs.into_num()?,
            },
        }))
    }

    fn parse_sum(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_term()?;
        loop {
            let build = match self.peek() {
                Some(Token::Plus) => NumExpr::Add,
                Some(Token::Minus) => NumExpr::Sub,
                _ => return Ok(lhs),
            };
            self.next();
            let rhs = self.parse_term()?.into_num()?;
            lhs = Expr::Num(build(Box::new(lhs.into_num()?), Box::new(rhs)));
        }
    }

    fn parse_term(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            let build = match self.peek() {
                Some(Token::Star) => NumExpr::Mul,
                Some(Token::Slash) => NumExpr::Div,
                Some(Token::Percent) => NumExpr::Mod,
                _ => return Ok(lhs),
            };
            self.next();
            let rhs = self.parse_unary()?.into_num()?;
            lhs = Expr::Num(build(Box::new(lhs.into_num()?), Box::new(rhs)));
        }
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        if self.eat(&Token::Minus) {
            let inner = self.nested(Self::parse_unary)?.into_num()?;
            return Ok(Expr::Num(NumExpr::Neg(Box::new(inner))));
        }
        if self.eat(&Token::Plus) {
            return Ok(Expr::Num(self.nested(Self::parse_unary)?.into_num()?));
        }
        self.parse_power()
    }

    /// `^` is right-associative and binds tighter than a leading minus: `-2^2` is `-(2^2)`.
    fn parse_power(&mut self) -> Result<Expr, String> {
        let base = self.parse_primary()?;
        if self.eat(&Token::Caret) {
            let exp = self.nested(Self::parse_unary)?.into_num()?;
            return Ok(Expr::Num(NumExpr::Pow(Box::new(base.into_num()?), Box::new(exp))));
        }
        Ok(base)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.next() {
            Some(Token::Num(x)) => Ok(Expr::Num(NumExpr::Lit(x))),
            Some(Token::Bool(b)) => Ok(Expr::Bool(BoolExpr::Lit(b))),
            Some(Token::Ident(name)) => {
                if self.eat(&Token::LParen) {
                    self.parse_call(&name)
                } else {
                    property_expr(self.kind, &name)
                }
            }
            Some(Token::LParen) => {
                let inner = self.nested(Self::parse_or)?;
                self.expect_rparen()?;
                Ok(inner)
            }
            Some(tok) => Err(format!("expected a number, property or '(', found '{tok}'")),
            None => Err("unexpected end of formula".to_string()),
        }
    }

    /// A property with arguments, such as `num_colorings(line(G), 3)`, up to its closing bracket.
    fn parse_applied(&mut self, name: &str) -> Result<Expr, String> {
        if !ALIASES.iter().any(|(alias, _)| *alias == name) && !crate::cat::is_name(self.kind, name) {
            return Err(format!("unknown function '{name}'"));
        }
        let mut text = format!("{name}(");
        let mut depth = 1;
        while depth > 0 {
            let tok = self.next().ok_or("unclosed '('")?;
            depth += i32::from(tok == Token::LParen) - i32::from(tok == Token::RParen);
            text.push_str(&tok.to_string());
        }
        property_expr(self.kind, &text)
    }

    fn parse_call(&mut self, name: &str) -> Result<Expr, String> {
        let Some(&(_, func, min_args, max_args)) = Func::TABLE.iter().find(|row| row.0 == name)
        else {
            return self.parse_applied(name);
        };
        let mut args = Vec::new();
        if self.peek() != Some(&Token::RParen) {
            args.push(self.nested(Self::parse_or)?.into_num()?);
            while self.eat(&Token::Comma) {
                args.push(self.nested(Self::parse_or)?.into_num()?);
            }
        }
        self.expect_rparen()?;
        if !(min_args..=max_args).contains(&args.len()) {
            let expected = match max_args {
                usize::MAX => format!("at least {min_args}"),
                _ if min_args == max_args => min_args.to_string(),
                _ => format!("{min_args} to {max_args}"),
            };
            return Err(format!(
                "function '{name}' expects {expected} argument(s), got {}",
                args.len()
            ));
        }
        Ok(Expr::Num(NumExpr::Call(func, args)))
    }
}

/// Resolve a property name or alias, with any arguments, to a typed atom that holds the canonical
/// name.
fn property_expr(kind: Kind, name: &str) -> Result<Expr, String> {
    let base = name.split('(').next().unwrap_or(name);
    let (canonical, value) = match ALIASES.iter().find(|(alias, _)| *alias == base) {
        Some((_, target)) => resolve_for(kind, &format!("{target}{}", &name[base.len()..])),
        None => resolve_for(kind, name),
    }?;
    Ok(match value {
        PropertyKind::Numeric => Expr::Num(NumExpr::Prop(canonical)),
        PropertyKind::Boolean => Expr::Bool(BoolExpr::BoolProp(canonical)),
    })
}

/// What formulas are evaluated on.
pub trait Subject {
    /// Which properties formulas about it can use.
    fn kind(&self) -> Kind;
    /// The value of a numeric property, or `None` if it has none.
    fn num(&self, name: &str) -> Option<f64>;
    /// The value of a true-or-false property, or `None` if it has none.
    fn flag(&self, name: &str) -> Option<bool>;
    /// Why a property has no value, if the reason is not that it is undefined.
    fn missing(&self, _name: &str) -> Option<String> {
        None
    }
}

impl<B: Bits> Subject for Graph<B> {
    fn kind(&self) -> Kind {
        Kind::Simple
    }
    fn num(&self, name: &str) -> Option<f64> {
        eval_num(self, name)
    }
    fn flag(&self, name: &str) -> Option<bool> {
        eval_bool(self, name)
    }
}

impl Subject for Structure {
    fn kind(&self) -> Kind {
        self.kind
    }
    fn num(&self, name: &str) -> Option<f64> {
        crate::cat::structure_num(self, name)
    }
    fn flag(&self, name: &str) -> Option<bool> {
        crate::cat::structure_flag(self, name)
    }
}

fn negate(e: BoolExpr) -> BoolExpr {
    match e {
        BoolExpr::Lit(b) => BoolExpr::Lit(!b),
        BoolExpr::Not(inner) => *inner,
        other => BoolExpr::Not(Box::new(other)),
    }
}

/// `a == b` on conditions. Comparing with `true` or `false` reduces to the other side, which
/// keeps its smooth penalty.
fn bool_equality(a: BoolExpr, b: BoolExpr) -> BoolExpr {
    match (a, b) {
        (BoolExpr::Lit(true), e) | (e, BoolExpr::Lit(true)) => e,
        (BoolExpr::Lit(false), e) | (e, BoolExpr::Lit(false)) => negate(e),
        (a, b) => BoolExpr::Iff(Box::new(a), Box::new(b)),
    }
}

/// Parse a declarative boolean formula into a [`BoolExpr`] AST.
///
/// Fails on unknown property names and on operands of the wrong type as well as on syntax
/// errors, so a formula that parses can be evaluated. Aliases are replaced by the registered
/// names. Errors that depend on the graph (division by zero, the diameter of a disconnected
/// graph) are reported by [`eval_formula`].
pub fn parse_formula(input: &str) -> Result<BoolExpr, String> {
    parse_formula_for(Kind::Simple, input)
}

/// [`parse_formula`] with the properties of another kind of graph.
pub fn parse_formula_for(kind: Kind, input: &str) -> Result<BoolExpr, String> {
    parse_expression(kind, input)?.into_bool()
}

/// Parse a formula, or an expression with a number as its value such as `size / order`.
pub fn parse_expression(kind: Kind, input: &str) -> Result<Expr, String> {
    let tokens = tokenize(input)?;
    if tokens.is_empty() {
        return Err("empty formula".to_string());
    }
    // A long chain of operators is a deep tree as well.
    if tokens.len() > 4000 {
        return Err("the formula is too long".to_string());
    }
    let mut parser = Parser { tokens, pos: 0, kind, depth: 0 };
    let expr = parser.parse_or()?;
    if let Some(tok) = parser.peek() {
        return Err(format!("unexpected '{tok}' after the end of the formula"));
    }
    Ok(expr)
}

/// Explain why evaluating `name` as a `kind` property gave no value.
fn missing_value<S: Subject + ?Sized>(g: &S, name: &str, kind: PropertyKind) -> String {
    match resolve_for(g.kind(), name) {
        Ok((_, actual)) if actual == kind => {
            g.missing(name).unwrap_or_else(|| format!("property '{name}' is undefined on this graph"))
        }
        Ok(_) if kind == PropertyKind::Numeric => format!("property '{name}' is not numeric"),
        Ok(_) => format!("property '{name}' is not boolean"),
        Err(e) => e,
    }
}

/// Evaluate a numeric expression, with an error where [`eval_formula`] would report one.
pub fn eval_number<S: Subject + ?Sized>(g: &S, expr: &NumExpr) -> Result<f64, String> {
    let x = eval_num_expr(g, expr)?;
    if x.is_nan() { Err("arithmetic result is undefined on this graph".to_string()) } else { Ok(x) }
}

fn eval_num_expr<S: Subject + ?Sized>(g: &S, expr: &NumExpr) -> Result<f64, String> {
    match expr {
        NumExpr::Lit(x) => Ok(*x),
        NumExpr::Prop(name) => {
            let x = g.num(name).ok_or_else(|| missing_value(g, name, PropertyKind::Numeric))?;
            let base = name.split('(').next().unwrap_or(name);
            if x.is_infinite() && !CAN_BE_INFINITE.contains(&base) {
                return Err(format!("'{name}' is too large to compare"));
            }
            Ok(x)
        }
        NumExpr::Neg(inner) => Ok(-eval_num_expr(g, inner)?),
        NumExpr::Add(a, b) => sum(eval_num_expr(g, a)?, eval_num_expr(g, b)?),
        NumExpr::Sub(a, b) => sum(eval_num_expr(g, a)?, -eval_num_expr(g, b)?),
        NumExpr::Mul(a, b) => Ok(eval_num_expr(g, a)? * eval_num_expr(g, b)?),
        NumExpr::Div(a, b) => {
            let denom = eval_num_expr(g, b)?;
            if denom.abs() <= 1e-12 {
                Err("division by zero in formula".to_string())
            } else {
                Ok(eval_num_expr(g, a)? / denom)
            }
        }
        NumExpr::Mod(a, b) => {
            let denom = eval_num_expr(g, b)?;
            if denom.abs() <= 1e-12 {
                Err("modulo by zero in formula".to_string())
            } else {
                let x = eval_num_expr(g, a)?;
                if x.is_finite() && x.abs() > MAX_EXACT { Err(inexact()) } else { Ok(x % denom) }
            }
        }
        NumExpr::Pow(a, b) => Ok(eval_num_expr(g, a)?.powf(eval_num_expr(g, b)?)),
        NumExpr::Call(func, args) => {
            let values = args
                .iter()
                .map(|e| eval_num_expr(g, e))
                .collect::<Result<Vec<f64>, String>>()?;
            func.apply(&values)
                .ok_or_else(|| format!("{}() is undefined for {values:?}", func.name()))
        }
    }
}

/// Properties whose value can be infinite by definition. Others that are infinite have a finite
/// value past the range of an `f64`.
pub(crate) const CAN_BE_INFINITE: [&str; 3] = ["girth", "odd_girth", "kirchhoff_index"];

/// Largest number up to which an `f64` holds every whole number.
const MAX_EXACT: f64 = 9_007_199_254_740_992.0;

fn inexact() -> String {
    "numbers above 2^53 are rounded, and these are too close to tell apart".to_string()
}

/// Whether two numbers are so large and so close that rounding may have made them equal or
/// changed their order.
fn too_close(l: f64, r: f64) -> bool {
    let size = l.abs().max(r.abs());
    size > MAX_EXACT && size.is_finite() && (l - r).abs() <= 1e-12 * size
}

/// `a + b`, unless almost nothing but the rounding of large numbers would be left.
fn sum(a: f64, b: f64) -> Result<f64, String> {
    if too_close(a, -b) { Err(inexact()) } else { Ok(a + b) }
}

/// Compare two numbers, neither of which is NaN. Fails if they are too large to tell.
fn eval_cmp(op: CmpOp, l: f64, r: f64) -> Result<bool, String> {
    if too_close(l, r) {
        return Err(inexact());
    }
    Ok(match op {
        // `l == r` covers two infinite values, whose difference is NaN.
        CmpOp::Eq => l == r || (l - r).abs() <= 1e-9,
        CmpOp::Ne => (l - r).abs() > 1e-9,
        CmpOp::Lt => l < r,
        CmpOp::Le => l <= r + 1e-9,
        CmpOp::Gt => l > r,
        CmpOp::Ge => l + 1e-9 >= r,
    })
}

/// Evaluate a parsed [`BoolExpr`] on `g`.
///
/// Returns `Err` when the truth value cannot be determined. An `&&` with a false side is
/// false, and an `||` with a true side is true, even if the other side is undefined on `g`.
pub fn eval_formula<S: Subject + ?Sized>(g: &S, expr: &BoolExpr) -> Result<bool, String> {
    match expr {
        BoolExpr::Lit(b) => Ok(*b),
        BoolExpr::Iff(a, b) => Ok(eval_formula(g, a)? == eval_formula(g, b)?),
        BoolExpr::BoolProp(name) => {
            g.flag(name).ok_or_else(|| missing_value(g, name, PropertyKind::Boolean))
        }
        BoolExpr::Cmp { op, lhs, rhs } => {
            eval_cmp(*op, eval_number(g, lhs)?, eval_number(g, rhs)?)
        }
        BoolExpr::Not(inner) => Ok(!eval_formula(g, inner)?),
        BoolExpr::And(a, b) => match eval_formula(g, a) {
            Ok(true) => eval_formula(g, b),
            Ok(false) => Ok(false),
            Err(e) => match eval_formula(g, b) {
                Ok(false) => Ok(false),
                _ => Err(e),
            },
        },
        BoolExpr::Or(a, b) => match eval_formula(g, a) {
            Ok(false) => eval_formula(g, b),
            Ok(true) => Ok(true),
            Err(e) => match eval_formula(g, b) {
                Ok(true) => Ok(true),
                _ => Err(e),
            },
        },
    }
}

fn penalty_cmp<S: Subject + ?Sized>(g: &S, op: CmpOp, lhs: &NumExpr, rhs: &NumExpr) -> f64 {
    let (Ok(l), Ok(r)) = (eval_num_expr(g, lhs), eval_num_expr(g, rhs)) else {
        return 1e6;
    };
    if l.is_nan() || r.is_nan() {
        return 1e6;
    }
    match eval_cmp(op, l, r) {
        Ok(true) => return 0.0,
        Ok(false) => {}
        Err(_) => return 1e6,
    }
    let penalty = match op {
        CmpOp::Le => (l - r).max(0.0),
        CmpOp::Ge => (r - l).max(0.0),
        CmpOp::Eq => (l - r).abs(),
        CmpOp::Ne => 1.0,
        CmpOp::Lt => (l - r + 0.01).max(0.01),
        CmpOp::Gt => (r - l + 0.01).max(0.01),
    };
    // An infinite value, such as the girth of a forest, must not make the energy infinite. Large
    // finite distances still keep their order.
    match penalty {
        f64::INFINITY => FAR,
        p if p > FAR => FAR + (p / FAR).ln(),
        p => p,
    }
}

/// Penalties grow only logarithmically from here on, and an undefined value counts as this far.
pub(crate) const FAR: f64 = 1e6;

/// Smooth non-negative penalty for `expr` on `g`. Guaranteed `0.0` iff
/// `eval_formula(g, expr) == Ok(true)`.
pub fn penalty_formula<S: Subject + ?Sized>(g: &S, expr: &BoolExpr) -> f64 {
    match expr {
        BoolExpr::Lit(_) | BoolExpr::Iff(..) => match eval_formula(g, expr) {
            Ok(true) => 0.0,
            Ok(false) => 1.0,
            Err(_) => 1e6,
        },
        BoolExpr::BoolProp(name) => match g.flag(name) {
            Some(true) => 0.0,
            Some(false) => 1.0,
            None => 1e6,
        },
        BoolExpr::Cmp { op, lhs, rhs } => penalty_cmp(g, *op, lhs, rhs),
        BoolExpr::Not(inner) => match inner.as_ref() {
            BoolExpr::BoolProp(name) => match g.flag(name) {
                Some(false) => 0.0,
                Some(true) => 1.0,
                None => 1e6,
            },
            BoolExpr::Cmp { op, lhs, rhs } => penalty_cmp(g, op.negate(), lhs, rhs),
            _ => match eval_formula(g, inner) {
                Ok(false) => 0.0,
                Ok(true) => 1.0,
                Err(_) => 1e6,
            },
        },
        BoolExpr::And(a, b) => penalty_formula(g, a) + penalty_formula(g, b),
        BoolExpr::Or(a, b) => penalty_formula(g, a).min(penalty_formula(g, b)),
    }
}

/// Adapter wrapping a parsed formula as a composable [`Constraint`] for
/// `crate::adaptive::solve_adaptive`.
#[derive(Clone, Debug)]
pub struct FormulaConstraint {
    source: String,
    expr: BoolExpr,
    /// Whether it uses a property that takes long to evaluate.
    costly: bool,
    /// [`crate::registry::effort`] of its slowest property.
    effort: u8,
    forbidden: Option<Forbidden>,
}

/// What a requirement forbids, if it is something that can be counted. The count tells much better
/// than the largest size or a yes or no how far a graph is from it, and a search can keep it up to
/// date.
#[derive(Clone, Copy, Debug)]
enum Forbidden {
    /// Cliques or independent sets with this many vertices.
    Sets { size: usize, independent: bool },
    /// Cycles of this length.
    Cycles(usize),
}

impl Forbidden {
    fn of(expr: &BoolExpr) -> Option<Self> {
        let length = |name: &str, of: &str| name.strip_prefix(of)?.strip_suffix(')')?.parse().ok().map(Forbidden::Cycles);
        if let BoolExpr::Not(inner) = expr {
            let BoolExpr::BoolProp(name) = &**inner else { return None };
            return length(name, "has_cycle_length(");
        }
        if let BoolExpr::Cmp { op: CmpOp::Eq | CmpOp::Le, lhs: NumExpr::Prop(name), rhs: NumExpr::Lit(0.0) } = expr {
            if let Some(cycles) = length(name, "num_cycles(") {
                return Some(cycles);
            }
        }
        let BoolExpr::Cmp { op, lhs: NumExpr::Prop(name), rhs: NumExpr::Lit(value) } = expr else { return None };
        let independent = match name.as_str() {
            "clique_number" => false,
            "independence_number" => true,
            _ => return None,
        };
        let size = match op {
            CmpOp::Le => value.floor() + 1.0,
            CmpOp::Lt => value.ceil(),
            _ => return None,
        };
        (2.0..=1e6).contains(&size).then_some(Forbidden::Sets { size: size as usize, independent })
    }

    fn count<B: Bits>(self, g: &Graph<B>, facts: &Facts) -> Option<u64> {
        match self {
            Forbidden::Sets { size, independent } => facts.sets(g, size, independent),
            Forbidden::Cycles(length) => facts.cycles_of_length(g, length),
        }
    }
}

impl FormulaConstraint {
    fn new(source: String, expr: BoolExpr) -> Self {
        let (mut costly, mut effort) = (false, 0);
        expr.visit_properties(&mut |name| {
            costly |= crate::cat::is_costly(name);
            effort = effort.max(crate::registry::effort(name));
        });
        let forbidden = Forbidden::of(&expr);
        // Cycles are counted from the edge that changed, which is quick even if one evaluation is not.
        costly &= !matches!(forbidden, Some(Forbidden::Cycles(_)));
        Self { source, expr, costly, effort, forbidden }
    }

    pub fn parse(input: &str) -> Result<Self, String> {
        let expr = parse_formula(input)?;
        Ok(Self::new(input.trim().to_string(), expr))
    }

    /// Parse a formula and flatten top-level `&&` / `and` conjuncts into
    /// independent `FormulaConstraint`s so `adaptive::solve_adaptive` can assign
    /// each conjunct its own Lagrangian weight.
    pub fn split_conjuncts(input: &str) -> Result<Vec<Self>, String> {
        let expr = parse_formula(input)?;
        let mut parts = Vec::new();
        flatten_and(expr, &mut parts);
        Ok(parts
            .into_iter()
            .map(|e| Self::new(format_bool_expr(&e), e))
            .collect())
    }

    pub fn expr(&self) -> &BoolExpr {
        &self.expr
    }
}

fn flatten_and(expr: BoolExpr, out: &mut Vec<BoolExpr>) {
    match expr {
        BoolExpr::And(a, b) => {
            flatten_and(*a, out);
            flatten_and(*b, out);
        }
        other => out.push(other),
    }
}

fn format_num_expr(expr: &NumExpr) -> String {
    match expr {
        NumExpr::Lit(x) => format!("{x}"),
        NumExpr::Prop(name) => name.clone(),
        NumExpr::Neg(inner) => format!("-{}", format_num_expr(inner)),
        NumExpr::Add(a, b) => format!("({} + {})", format_num_expr(a), format_num_expr(b)),
        NumExpr::Sub(a, b) => format!("({} - {})", format_num_expr(a), format_num_expr(b)),
        NumExpr::Mul(a, b) => format!("({} * {})", format_num_expr(a), format_num_expr(b)),
        NumExpr::Div(a, b) => format!("({} / {})", format_num_expr(a), format_num_expr(b)),
        NumExpr::Mod(a, b) => format!("({} % {})", format_num_expr(a), format_num_expr(b)),
        NumExpr::Pow(a, b) => format!("({})^({})", format_num_expr(a), format_num_expr(b)),
        NumExpr::Call(func, args) => {
            let args: Vec<String> = args.iter().map(format_num_expr).collect();
            format!("{}({})", func.name(), args.join(", "))
        }
    }
}

pub(crate) fn format_bool_expr(expr: &BoolExpr) -> String {
    match expr {
        BoolExpr::Lit(b) => b.to_string(),
        BoolExpr::Iff(a, b) => format!("({}) == ({})", format_bool_expr(a), format_bool_expr(b)),
        BoolExpr::BoolProp(name) => name.clone(),
        BoolExpr::Cmp { op, lhs, rhs } => {
            format!("{} {} {}", format_num_expr(lhs), op.symbol(), format_num_expr(rhs))
        }
        BoolExpr::Not(inner) => format!("!({})", format_bool_expr(inner)),
        BoolExpr::And(a, b) => format!("{} && {}", format_bool_expr(a), format_bool_expr(b)),
        BoolExpr::Or(a, b) => format!("({} || {})", format_bool_expr(a), format_bool_expr(b)),
    }
}

impl<B: Bits> Constraint<B> for FormulaConstraint {
    fn costly(&self) -> bool {
        self.costly
    }

    fn name(&self) -> &str {
        &self.source
    }

    fn effort(&self) -> u8 {
        self.effort
    }

    fn penalty_from(&self, g: &Graph<B>, facts: &Facts) -> f64 {
        if let Some(count) = self.forbidden.and_then(|f| f.count(g, facts)) {
            return count as f64;
        }
        penalty_formula(&Watched { graph: g, facts }, &self.expr)
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        penalty_formula(g, &self.expr)
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        match eval_formula(g, &self.expr) {
            Ok(true) => Certificate {
                property: self.source.clone(),
                satisfied: true,
                evidence: format!("formula '{}' holds", self.source),
            },
            Ok(false) => Certificate {
                property: self.source.clone(),
                satisfied: false,
                evidence: format!("formula '{}' violated", self.source),
            },
            Err(err) => Certificate {
                property: self.source.clone(),
                satisfied: false,
                evidence: format!("formula '{}' error: {err}", self.source),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;
    use crate::adaptive::solve_adaptive;

    fn k4() -> BitGraph {
        let mut g = BitGraph::empty(4);
        for u in 0..4 {
            for v in (u + 1)..4 {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn c5() -> BitGraph {
        let mut g = BitGraph::empty(5);
        for u in 0..5 {
            g.add_edge(u, (u + 1) % 5);
        }
        g
    }

    #[test]
    fn bounds_on_cliques_and_independent_sets_are_counted() {
        let mut c7 = Graph::<u128>::empty(7);
        (0..7).for_each(|v| {
            c7.add_edge(v, (v + 1) % 7);
        });
        for (text, sets) in [
            // The 7-cycle has 7 independent sets with 3 vertices, 14 with 2, and 7 edges.
            ("independence_number <= 2", 7.0),
            ("independence_number < 2.5", 7.0),
            ("independence_number < 2", 14.0),
            ("independence_number <= 3", 0.0),
            ("clique_number <= 1", 7.0),
            ("clique_number < 3", 0.0),
            ("!has_cycle_length(7)", 1.0),
            ("num_cycles(7) == 0", 1.0),
            ("!has_cycle_length(6)", 0.0),
        ] {
            let c = FormulaConstraint::parse(text).unwrap();
            assert_eq!(c.penalty_from(&c7, &Facts::default()), sets, "{text}");
            assert_eq!(Constraint::<u128>::penalty(&c, &c7) == 0.0, sets == 0.0, "{text}");
            assert_eq!(c.verify(&c7).satisfied, sets == 0.0, "{text}");
        }
    }

    #[test]
    fn parse_and_eval_across_all_three_modules() {
        let c5_g = c5();
        let k4_g = k4();

        // hard + structural
        let f1 = parse_formula("chromatic_number > clique_number && is_triangle_free")
            .expect("valid formula");
        assert_eq!(eval_formula(&c5_g, &f1), Ok(true));
        assert_eq!(penalty_formula(&c5_g, &f1), 0.0);
        assert_eq!(eval_formula(&k4_g, &f1), Ok(false));
        assert!(penalty_formula(&k4_g, &f1) > 0.0);

        // spectral_chem arithmetic
        let f2 = parse_formula("first_zagreb_index + second_zagreb_index >= 50")
            .expect("valid formula");
        assert_eq!(eval_formula(&k4_g, &f2), Ok(true)); // 36 + 54 = 90
        assert_eq!(eval_formula(&c5_g, &f2), Ok(false)); // 20 + 20 = 40
        assert!((penalty_formula(&c5_g, &f2) - 10.0).abs() < 1e-9);

        // word operators & parentheses
        let f3 = parse_formula("is_outerplanar and !is_complete").expect("valid formula");
        assert_eq!(eval_formula(&c5_g, &f3), Ok(true));
        assert_eq!(eval_formula(&k4_g, &f3), Ok(false));

        // parenthesized arithmetic on LHS of comparison
        let f4 = parse_formula("(first_zagreb_index + second_zagreb_index) / 2 == 45")
            .expect("valid formula");
        assert_eq!(eval_formula(&k4_g, &f4), Ok(true));
    }

    #[test]
    fn operator_precedence_and_errors() {
        let c5_g = c5();
        // not > and > or: `true || false && false` == `true || (false && false)` == true
        let f = parse_formula("is_triangle_free || is_complete && is_bipartite")
            .expect("valid precedence formula");
        assert_eq!(eval_formula(&c5_g, &f), Ok(true));

        let f_paren = parse_formula("(is_triangle_free || is_complete) && is_bipartite")
            .expect("valid parenthesized formula");
        assert_eq!(eval_formula(&c5_g, &f_paren), Ok(false));

        assert!(parse_formula("").is_err());
        assert!(parse_formula("num_triangles = ").is_err());
        assert!(parse_formula("is_connected & is_planar").is_err());
        assert!(parse_formula("(is_connected").is_err());
        assert!(parse_formula("is_connected )").is_err());
    }

    #[test]
    fn parsing_rejects_unknown_names_and_type_mistakes() {
        for (src, expected) in [
            ("girht >= 3", "unknown property 'girht'"),
            ("is_connected || !(2 * girht > 1)", "unknown property 'girht'"),
            ("sqr(order) > 1", "unknown function 'sqr'"),
            ("order", "'order' is a number"),
            ("is_planar && order", "'order' is a number"),
            ("is_planar > 2", "'is_planar' is true or false"),
            ("is_planar == 1", "'is_planar' is true or false"),
            ("is_planar < is_cubic", "only with == or !="),
            ("sqrt(order, size) > 1", "expects 1 argument(s), got 2"),
            ("girth ≥ 3", "unexpected character '≥'"),
            ("1 < order < 5", "unexpected '<'"),
            ("2e > 1", "invalid number literal '2e'"),
        ] {
            let err = parse_formula(src).expect_err(src);
            assert!(err.contains(expected), "{src}: {err}");
        }
    }

    #[test]
    fn evaluates_the_whole_formula_language() {
        let g = k4();
        for (src, expected) in [
            ("chi >= 4 && n == 4 && Delta == 3 && planar", true),
            ("is_hamiltonian == true", true),
            ("is_hamiltonian != true", false),
            ("false == is_bipartite", true),
            ("is_planar == is_hamiltonian", true),
            ("is_planar != is_bipartite", true),
            ("(chi >= 9) == false", true),
            ("true && !false", true),
            ("-2^2 == -4 && 2^-1 == 0.5 && 2^3^2 == 512", true),
            ("-order % 3 == -1 && +order == 4", true),
            ("size <= 6e0 && size > 5.5E+0", true),
            ("abs(-2) + min(3, 1, 2) + max(3, 1) == 6", true),
            ("sqrt(n) == 2 && pow(2, 3) == 8 && ln(1) == 0", true),
            ("floor(2.7) == 2 && ceil(2.1) == 3 && round(2.5) == 3 && round(-2.5) == -2", true),
            ("log(100) == 2 && log(8, 2) == 3", true),
        ] {
            let f = parse_formula(src).unwrap_or_else(|e| panic!("{src}: {e}"));
            assert_eq!(eval_formula(&g, &f), Ok(expected), "{src}");
            assert_eq!(penalty_formula(&g, &f) == 0.0, expected, "{src}");
        }
        for src in ["sqrt(-n) > 0", "ln(0) < 1", "log(4, 1) > 0", "n % 0 == 0", "(-8)^0.5 < 1"] {
            assert!(eval_formula(&g, &parse_formula(src).unwrap()).is_err(), "{src}");
        }
    }

    #[test]
    fn penalties_stay_finite_for_infinite_values() {
        let forest = BitGraph::empty(3);
        for src in ["girth <= 4", "girth == 4", "girth < 4"] {
            assert_eq!(penalty_formula(&forest, &parse_formula(src).unwrap()), 1e6, "{src}");
        }
    }

    #[test]
    fn aliases_mean_registered_properties() {
        for (alias, target) in ALIASES {
            assert!(resolve_for(Kind::Simple, target).is_ok(), "{alias} -> {target}");
        }
        for (name, ..) in Func::TABLE {
            assert!(resolve_for(Kind::Simple, name).is_err(), "{name} is a function and a property");
        }
    }

    #[test]
    fn expressions_can_be_numbers() {
        let Ok(Expr::Num(e)) = parse_expression(Kind::Simple, "num_colorings(3) / size") else { panic!() };
        assert_eq!(eval_number(&c5(), &e), Ok(6.0));
        let Ok(Expr::Num(e)) = parse_expression(Kind::Simple, "girth - girth") else { panic!() };
        assert!(eval_number(&BitGraph::empty(3), &e).is_err());
        assert!(matches!(parse_expression(Kind::Simple, "size > 2"), Ok(Expr::Bool(_))));
    }

    #[test]
    fn undefined_subformulas_only_matter_when_they_decide_the_result() {
        let g = BitGraph::empty(3); // disconnected: diameter undefined, girth infinite
        let eval = |src: &str| eval_formula(&g, &parse_formula(src).expect("parses"));

        assert!(eval("diameter <= 2").unwrap_err().contains("undefined"));
        assert!(eval("!(diameter <= 2)").is_err());
        assert!(eval("girth - girth >= 0").is_err());
        assert_eq!(eval("diameter <= 2 && is_connected"), Ok(false));
        assert_eq!(eval("is_connected && diameter <= 2"), Ok(false));
        assert_eq!(eval("diameter <= 2 || !is_connected"), Ok(true));
        assert!(eval("diameter <= 2 || is_connected").is_err());
        assert!(eval("diameter <= 2 && !is_connected").is_err());
        assert_eq!(eval("girth == girth"), Ok(true));
        assert_eq!(eval("girth <= 10"), Ok(false));
    }

    #[test]
    fn formula_constraint_drives_adaptive_solver() {
        let mut path = BitGraph::empty(10);
        for i in 0..9 {
            path.add_edge(i, i + 1);
        }
        let c = FormulaConstraint::parse(
            "is_connected && num_triangles = 0 && diameter <= 2 && max_degree <= 4",
        )
        .expect("valid formula constraint");
        let constraints: Vec<Box<dyn Constraint>> = vec![Box::new(c)];
        // One start in a few succeeds.
        let mut runs = (0..40).map(|seed| solve_adaptive(path.clone(), &constraints, false, 20_000, seed));
        let res = runs.find(|res| res.found).expect("a graph that satisfies the formula");
        assert!(res.certificates.iter().all(|cert| cert.satisfied));
    }

    #[test]
    fn rounded_and_overflowing_numbers_are_never_certified() {
        let g = BitGraph::empty(60);
        let holds = |src: &str| eval_formula(&g, &parse_formula(src).unwrap());
        for src in [
            "num_independent_sets == 2^60 + 1",
            "num_independent_sets - 2^60 == 0",
            "num_independent_sets % 2 == 0",
            "num_colorings(1000000000) == 5 * num_colorings(999999999)",
            "num_colorings(1000000000) > num_colorings(999999999)",
        ] {
            assert!(holds(src).is_err(), "{src}");
            assert!(penalty_formula(&g, &parse_formula(src).unwrap()) > 0.0, "{src}");
        }
        assert_eq!(holds("num_independent_sets > 2^59"), Ok(true));
        assert_eq!(holds("num_independent_sets == 2^59"), Ok(false));
        assert_eq!(holds("girth == girth"), Ok(true));
    }

    #[test]
    fn deep_and_long_formulas_are_errors() {
        for src in [
            format!("{}1{} == 1", "(".repeat(20_000), ")".repeat(20_000)),
            format!("{} is_connected", "not ".repeat(3_000)),
            format!("1{} == 1", "^1".repeat(1_500)),
            format!("1{} > 1", "+1".repeat(50_000)),
        ] {
            assert!(parse_formula(&src).is_err());
        }
        assert!(parse_formula(&format!("{}1{} == 1", "(".repeat(60), ")".repeat(60))).is_ok());
    }

    #[test]
    fn split_conjuncts_flattens_top_level_and() {
        let parts = FormulaConstraint::split_conjuncts(
            "is_connected && num_triangles = 0 && max_degree <= 4 && diameter <= 2",
        )
        .expect("valid conjunction");
        assert_eq!(parts.len(), 4);
        assert_eq!(Constraint::<u128>::name(&parts[0]), "is_connected");
        assert_eq!(Constraint::<u128>::name(&parts[1]), "num_triangles == 0");
        assert_eq!(Constraint::<u128>::name(&parts[2]), "max_degree <= 4");
        assert_eq!(Constraint::<u128>::name(&parts[3]), "diameter <= 2");
    }
}
