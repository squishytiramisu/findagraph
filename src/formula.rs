//! Declarative formula parser, evaluator, smooth penalty compiler, and
//! [`Constraint`] adapter over all graph properties in `crate::registry`.
//!
//! Pure Rust `std`, zero external crates.

use crate::adaptive::Constraint;
use crate::bits::Bits;
use crate::graph::Graph;
use crate::registry::{eval_bool, eval_num, property_kind, PropertyKind};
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
    fn negate(self) -> Self {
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

/// Boolean formula AST combining boolean property atoms, numeric comparisons,
/// and logical connectives (`not` / `!`, `and` / `&&`, `or` / `||`).
#[derive(Clone, Debug, PartialEq)]
pub enum BoolExpr {
    BoolProp(String),
    Cmp {
        op: CmpOp,
        lhs: NumExpr,
        rhs: NumExpr,
    },
    Not(Box<BoolExpr>),
    And(Box<BoolExpr>, Box<BoolExpr>),
    Or(Box<BoolExpr>, Box<BoolExpr>),
}

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Num(f64),
    Ident(String),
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

impl Token {
    fn continues_num_or_cmp(&self) -> bool {
        matches!(
            self,
            Token::Plus
                | Token::Minus
                | Token::Star
                | Token::Slash
                | Token::Eq
                | Token::Ne
                | Token::Lt
                | Token::Le
                | Token::Gt
                | Token::Ge
        )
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
                let slice = &input[start..i];
                let val: f64 = slice
                    .parse()
                    .map_err(|_| format!("invalid number literal '{slice}' at byte {start}"))?;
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
                } else {
                    tokens.push(Token::Ident(ident.to_string()));
                }
            }
            _ => return Err(format!("unexpected character '{ch}' at byte {i}")),
        }
    }

    Ok(tokens)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn next(&mut self) -> Option<Token> {
        if self.pos < self.tokens.len() {
            let tok = self.tokens[self.pos].clone();
            self.pos += 1;
            Some(tok)
        } else {
            None
        }
    }

    fn parse_or(&mut self) -> Result<BoolExpr, String> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(Token::Or)) {
            self.next();
            let rhs = self.parse_and()?;
            lhs = BoolExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<BoolExpr, String> {
        let mut lhs = self.parse_not()?;
        while matches!(self.peek(), Some(Token::And)) {
            self.next();
            let rhs = self.parse_not()?;
            lhs = BoolExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_not(&mut self) -> Result<BoolExpr, String> {
        if matches!(self.peek(), Some(Token::Not)) {
            self.next();
            let inner = self.parse_not()?;
            return Ok(BoolExpr::Not(Box::new(inner)));
        }
        self.parse_atom_bool()
    }

    fn parse_atom_bool(&mut self) -> Result<BoolExpr, String> {
        if matches!(self.peek(), Some(Token::LParen)) {
            let saved = self.pos;
            self.next(); // consume '('
            if let Ok(inner) = self.parse_or() {
                if matches!(self.peek(), Some(Token::RParen)) {
                    self.next(); // consume ')'
                    if !self.peek().is_some_and(Token::continues_num_or_cmp) {
                        return Ok(inner);
                    }
                }
            }
            // Backtrack and parse as a numeric comparison starting with '('.
            self.pos = saved;
            return self.parse_cmp();
        }

        if let Some(Token::Ident(name)) = self.peek().cloned() {
            let after = self.tokens.get(self.pos + 1);
            if !after.is_some_and(Token::continues_num_or_cmp) {
                self.next();
                return Ok(BoolExpr::BoolProp(name));
            }
        }

        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<BoolExpr, String> {
        let lhs = self.parse_num_expr()?;
        let op = match self.next() {
            Some(Token::Eq) => CmpOp::Eq,
            Some(Token::Ne) => CmpOp::Ne,
            Some(Token::Lt) => CmpOp::Lt,
            Some(Token::Le) => CmpOp::Le,
            Some(Token::Gt) => CmpOp::Gt,
            Some(Token::Ge) => CmpOp::Ge,
            Some(tok) => return Err(format!("expected comparison operator, found {tok:?}")),
            None => return Err("expected comparison operator, found end of formula".to_string()),
        };
        let rhs = self.parse_num_expr()?;
        Ok(BoolExpr::Cmp { op, lhs, rhs })
    }

    fn parse_num_expr(&mut self) -> Result<NumExpr, String> {
        let mut lhs = self.parse_term()?;
        loop {
            match self.peek() {
                Some(Token::Plus) => {
                    self.next();
                    let rhs = self.parse_term()?;
                    lhs = NumExpr::Add(Box::new(lhs), Box::new(rhs));
                }
                Some(Token::Minus) => {
                    self.next();
                    let rhs = self.parse_term()?;
                    lhs = NumExpr::Sub(Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_term(&mut self) -> Result<NumExpr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            match self.peek() {
                Some(Token::Star) => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = NumExpr::Mul(Box::new(lhs), Box::new(rhs));
                }
                Some(Token::Slash) => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = NumExpr::Div(Box::new(lhs), Box::new(rhs));
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<NumExpr, String> {
        if matches!(self.peek(), Some(Token::Minus)) {
            self.next();
            let inner = self.parse_unary()?;
            return Ok(NumExpr::Neg(Box::new(inner)));
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<NumExpr, String> {
        match self.next() {
            Some(Token::Num(x)) => Ok(NumExpr::Lit(x)),
            Some(Token::Ident(name)) => Ok(NumExpr::Prop(name)),
            Some(Token::LParen) => {
                let inner = self.parse_num_expr()?;
                match self.next() {
                    Some(Token::RParen) => Ok(inner),
                    Some(tok) => Err(format!("expected ')', found {tok:?}")),
                    None => Err("unclosed '(' in numeric expression".to_string()),
                }
            }
            Some(tok) => Err(format!("expected number, property, or '(', found {tok:?}")),
            None => Err("unexpected end of formula in numeric expression".to_string()),
        }
    }
}

/// Parse a declarative boolean formula into a [`BoolExpr`] AST.
pub fn parse_formula(input: &str) -> Result<BoolExpr, String> {
    let tokens = tokenize(input)?;
    if tokens.is_empty() {
        return Err("empty formula".to_string());
    }
    let mut parser = Parser { tokens, pos: 0 };
    let expr = parser.parse_or()?;
    if let Some(tok) = parser.peek() {
        return Err(format!("unexpected trailing token {tok:?}"));
    }
    Ok(expr)
}

/// Check that every property in `expr` exists and is used with the right type.
///
/// These mistakes make a formula invalid on every graph, so callers can reject it before
/// searching. Errors that depend on the graph (division by zero, the diameter of a
/// disconnected graph) are not detected here; [`eval_formula`] reports those.
pub fn validate_formula(expr: &BoolExpr) -> Result<(), String> {
    match expr {
        BoolExpr::BoolProp(name) => match property_kind(name) {
            Some(PropertyKind::Boolean) => Ok(()),
            Some(PropertyKind::Numeric) => Err(format!(
                "'{name}' is a numeric property; compare it with a number, e.g. '{name} >= 1'"
            )),
            None => Err(unknown_property(name)),
        },
        BoolExpr::Cmp { lhs, rhs, .. } => {
            validate_num_expr(lhs)?;
            validate_num_expr(rhs)
        }
        BoolExpr::Not(inner) => validate_formula(inner),
        BoolExpr::And(a, b) | BoolExpr::Or(a, b) => {
            validate_formula(a)?;
            validate_formula(b)
        }
    }
}

fn validate_num_expr(expr: &NumExpr) -> Result<(), String> {
    match expr {
        NumExpr::Lit(_) => Ok(()),
        NumExpr::Prop(name) => match property_kind(name) {
            Some(PropertyKind::Numeric) => Ok(()),
            Some(PropertyKind::Boolean) => Err(format!(
                "'{name}' is a boolean property and cannot be used as a number; write '{name}' or '!{name}'"
            )),
            None => Err(unknown_property(name)),
        },
        NumExpr::Neg(inner) => validate_num_expr(inner),
        NumExpr::Add(a, b) | NumExpr::Sub(a, b) | NumExpr::Mul(a, b) | NumExpr::Div(a, b) => {
            validate_num_expr(a)?;
            validate_num_expr(b)
        }
    }
}

fn unknown_property(name: &str) -> String {
    format!("unknown property '{name}' (see --list-props)")
}

/// Explain why evaluating `name` as a `kind` property gave no value.
fn missing_value(name: &str, kind: PropertyKind) -> String {
    match property_kind(name) {
        Some(actual) if actual == kind => format!("property '{name}' is undefined on this graph"),
        Some(_) if kind == PropertyKind::Numeric => format!("property '{name}' is not numeric"),
        Some(_) => format!("property '{name}' is not boolean"),
        None => unknown_property(name),
    }
}

fn eval_num_expr<B: Bits>(g: &Graph<B>, expr: &NumExpr) -> Result<f64, String> {
    match expr {
        NumExpr::Lit(x) => Ok(*x),
        NumExpr::Prop(name) => {
            eval_num(g, name).ok_or_else(|| missing_value(name, PropertyKind::Numeric))
        }
        NumExpr::Neg(inner) => Ok(-eval_num_expr(g, inner)?),
        NumExpr::Add(a, b) => Ok(eval_num_expr(g, a)? + eval_num_expr(g, b)?),
        NumExpr::Sub(a, b) => Ok(eval_num_expr(g, a)? - eval_num_expr(g, b)?),
        NumExpr::Mul(a, b) => Ok(eval_num_expr(g, a)? * eval_num_expr(g, b)?),
        NumExpr::Div(a, b) => {
            let denom = eval_num_expr(g, b)?;
            if denom.abs() <= 1e-12 {
                Err("division by zero in formula".to_string())
            } else {
                Ok(eval_num_expr(g, a)? / denom)
            }
        }
    }
}

fn eval_cmp(op: CmpOp, l: f64, r: f64) -> bool {
    if l.is_nan() || r.is_nan() {
        return false;
    }
    match op {
        // `l == r` covers two infinite values, whose difference is NaN.
        CmpOp::Eq => l == r || (l - r).abs() <= 1e-9,
        CmpOp::Ne => (l - r).abs() > 1e-9,
        CmpOp::Lt => l < r,
        CmpOp::Le => l <= r + 1e-9,
        CmpOp::Gt => l > r,
        CmpOp::Ge => l + 1e-9 >= r,
    }
}

/// Evaluate a parsed [`BoolExpr`] on `g`.
///
/// Returns `Err` when the truth value cannot be determined. An `&&` with a false side is
/// false, and an `||` with a true side is true, even if the other side is undefined on `g`.
pub fn eval_formula<B: Bits>(g: &Graph<B>, expr: &BoolExpr) -> Result<bool, String> {
    match expr {
        BoolExpr::BoolProp(name) => {
            eval_bool(g, name).ok_or_else(|| missing_value(name, PropertyKind::Boolean))
        }
        BoolExpr::Cmp { op, lhs, rhs } => {
            let l = eval_num_expr(g, lhs)?;
            let r = eval_num_expr(g, rhs)?;
            if l.is_nan() || r.is_nan() {
                return Err("arithmetic result is undefined on this graph".to_string());
            }
            Ok(eval_cmp(*op, l, r))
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

fn penalty_cmp<B: Bits>(g: &Graph<B>, op: CmpOp, lhs: &NumExpr, rhs: &NumExpr) -> f64 {
    let (Ok(l), Ok(r)) = (eval_num_expr(g, lhs), eval_num_expr(g, rhs)) else {
        return 1e6;
    };
    if l.is_nan() || r.is_nan() {
        return 1e6;
    }
    if eval_cmp(op, l, r) {
        return 0.0;
    }
    match op {
        CmpOp::Le => (l - r).max(0.0),
        CmpOp::Ge => (r - l).max(0.0),
        CmpOp::Eq => (l - r).abs(),
        CmpOp::Ne => 1.0,
        CmpOp::Lt => (l - r + 0.01).max(0.01),
        CmpOp::Gt => (r - l + 0.01).max(0.01),
    }
}

/// Smooth non-negative penalty for `expr` on `g`. Guaranteed `0.0` iff
/// `eval_formula(g, expr) == Ok(true)`.
pub fn penalty_formula<B: Bits>(g: &Graph<B>, expr: &BoolExpr) -> f64 {
    match expr {
        BoolExpr::BoolProp(name) => match eval_bool(g, name) {
            Some(true) => 0.0,
            Some(false) => 1.0,
            None => 1e6,
        },
        BoolExpr::Cmp { op, lhs, rhs } => penalty_cmp(g, *op, lhs, rhs),
        BoolExpr::Not(inner) => match inner.as_ref() {
            BoolExpr::BoolProp(name) => match eval_bool(g, name) {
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
}

impl FormulaConstraint {
    pub fn parse(input: &str) -> Result<Self, String> {
        let expr = parse_formula(input)?;
        Ok(Self {
            source: input.trim().to_string(),
            expr,
        })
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
            .map(|e| Self {
                source: format_bool_expr(&e),
                expr: e,
            })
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
    }
}

fn format_bool_expr(expr: &BoolExpr) -> String {
    match expr {
        BoolExpr::BoolProp(name) => name.clone(),
        BoolExpr::Cmp { op, lhs, rhs } => {
            let sym = match op {
                CmpOp::Eq => "==",
                CmpOp::Ne => "!=",
                CmpOp::Lt => "<",
                CmpOp::Le => "<=",
                CmpOp::Gt => ">",
                CmpOp::Ge => ">=",
            };
            format!("{} {sym} {}", format_num_expr(lhs), format_num_expr(rhs))
        }
        BoolExpr::Not(inner) => format!("!({})", format_bool_expr(inner)),
        BoolExpr::And(a, b) => format!("{} && {}", format_bool_expr(a), format_bool_expr(b)),
        BoolExpr::Or(a, b) => format!("({} || {})", format_bool_expr(a), format_bool_expr(b)),
    }
}

impl<B: Bits> Constraint<B> for FormulaConstraint {
    fn name(&self) -> &str {
        &self.source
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
    fn validate_rejects_unknown_and_mistyped_properties() {
        let check = |src: &str| validate_formula(&parse_formula(src).expect("parses"));

        assert!(check("girht >= 3").unwrap_err().contains("unknown property 'girht'"));
        assert!(check("is_hamiltonian == true").unwrap_err().contains("boolean property"));
        assert!(check("order").unwrap_err().contains("numeric property"));
        // Mistakes are found even where evaluation would short-circuit past them.
        assert!(check("is_connected || !(2 * girht > 1)").is_err());

        assert_eq!(check("girth >= 3 && !is_hamiltonian || size / order < 2"), Ok(()));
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
        let mut init = BitGraph::empty(10);
        for i in 0..9 {
            init.add_edge(i, i + 1);
        }
        let c = FormulaConstraint::parse(
            "is_connected && num_triangles = 0 && diameter <= 2 && max_degree <= 4",
        )
        .expect("valid formula constraint");
        let constraints: Vec<Box<dyn Constraint>> = vec![Box::new(c)];
        let res = solve_adaptive(init, &constraints, false, 150_000, 42);
        assert!(res.found, "expected adaptive solver to satisfy formula constraint (certs={:?})", res.certificates);
        assert!(res.certificates.iter().all(|cert| cert.satisfied));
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
