//! WebAssembly exports for the Combinations view: which values of nine parameters occur together.

use crate::proof::joint::{chosen, decide, describe, explain, parse_values, Decision, Values, PARAMETERS};
use crate::wasm::{finish, json_list, json_str, read_input};

/// The parameters as JSON `{ ok, value: [{ symbol, label }] }`.
#[no_mangle]
pub extern "C" fn wasm_list_parameters() -> i32 {
    let parameters = PARAMETERS.iter().map(|p| {
        format!("{{\"symbol\":{},\"label\":{}}}", json_str(&p.symbol.to_string()), json_str(p.label))
    });
    finish(Ok(format!("{{\"ok\":true,\"value\":{}}}", json_list(parameters))))
}

/// Decide every cell of a table. The lines of the input are the parameter of the rows, the
/// parameter of the columns, the largest value of both, and the fixed values as in `n=9, ω=3`.
/// Returns `{ ok, about, rows }`: a sentence about the chosen parameters, and for each row a
/// string with `x` for impossible, `o` for possible and `?` for not decided.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_combination_table(ptr: *const u8, len: usize) -> i32 {
    match read_input(ptr, len) {
        Some(input) => finish(combination_table(input)),
        None => 0,
    }
}

fn combination_table(input: &str) -> Result<String, String> {
    let mut lines = input.lines();
    let mut line = || lines.next().unwrap_or("").trim();
    let (row, column, largest, fixed) = (line(), line(), line(), line());
    let largest: u64 = largest.parse().ok().filter(|&x| x <= 60).ok_or("the largest value must be 0 to 60")?;
    let values_at = |i: u64, j: u64| parse_values(&format!("{fixed}, {row}={i}, {column}={j}"));
    let mut rows = Vec::new();
    for i in 0..=largest {
        let mut cells = String::new();
        for j in 0..=largest {
            cells.push(match decide(&values_at(i, j)?)? {
                Decision::Impossible(_) | Decision::NotInTable | Decision::Refuted(_) => 'x',
                Decision::Possible(..) | Decision::Example(_) => 'o',
                Decision::Open(_) => '?',
            });
        }
        rows.push(json_str(&cells));
    }
    let about = json_str(&describe(chosen(&values_at(0, 0)?)));
    Ok(format!("{{\"ok\":true,\"about\":{about},\"rows\":{}}}", json_list(rows.into_iter())))
}

/// Explain the decision for values such as `n=9, ω=3`. Returns `{ ok, text, graph6, query }`, where
/// `graph6` is a graph with these values, and `query` searches for one if they are not decided.
/// Both can be null.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_explain_combination(ptr: *const u8, len: usize) -> i32 {
    match read_input(ptr, len) {
        Some(input) => finish(explain_combination(input)),
        None => 0,
    }
}

fn explain_combination(input: &str) -> Result<String, String> {
    let values = parse_values(input)?;
    let decision = decide(&values)?;
    let graph6 = match decision {
        Decision::Possible(_, Some(graph6)) | Decision::Example(graph6) => json_str(graph6),
        _ => "null".to_string(),
    };
    let query = match (values[0], decision) {
        (Some(n), Decision::Open(_) | Decision::Possible(_, None)) => json_str(&search_query(n, &values)),
        _ => "null".to_string(),
    };
    let text = json_str(&explain(&values)?);
    Ok(format!("{{\"ok\":true,\"text\":{text},\"graph6\":{graph6},\"query\":{query}}}"))
}

/// The values as a query for the search.
fn search_query(n: u64, values: &Values) -> String {
    let others = (1..PARAMETERS.len()).filter_map(|i| Some(format!(", {} == {}", PARAMETERS[i].property, values[i]?)));
    format!("n={n}{}", others.collect::<String>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_marks_every_cell() {
        let json = combination_table("ω\nν\n3\n\n").unwrap();
        assert!(json.contains(r#""rows":["xxxx","oxxx","xooo","xooo"]"#), "{json}");
        let json = combination_table("ω\nα\n5\nn=43").unwrap();
        assert!(json.contains('?') && json.contains("Ramsey"), "{json}");
    }

    #[test]
    fn an_example_comes_with_the_explanation() {
        assert!(explain_combination("n=5, ω=2, α=2").unwrap().contains(r#""graph6":"D"#));
        assert!(explain_combination("ω=4, ν=1").unwrap().contains(r#""graph6":null"#));
        assert!(explain_combination("n=12, ω=3, α=5").unwrap().contains(r#""query":"n=12, clique_number == 3, independence_number == 5""#));
        assert!(combination_table("n\nn\n3\n").is_err());
        assert!(combination_table("n\nω\n900\n").is_err());
    }
}
