//! Standard nauty / House-of-Graphs `graph6` encoder and decoder in pure Rust `std`.
//!
//! Specification:
//! - Header:
//!   - `0 <= n <= 62`: single byte `(n as u8) + 63`.
//!   - `63 <= n <= 258047`: `126` followed by three 6-bit big-endian bytes, each `+ 63`.
//! - Payload:
//!   - Upper triangle of the adjacency matrix in column-major order:
//!     for `j in 1..n`, for `i in 0..j`, emit bit `1` if `(i, j)` is an edge else `0`.
//!   - Bits are packed 6 per byte MSB-first, zero-padded in the final chunk,
//!     and each 6-bit value is offset by `+ 63` (ASCII `63..=126`, `'?'..='~'`).

use crate::graph::bits::Bits;
use crate::graph::{Graph, MAX_VERTICES};

const OFFSET: u8 = 63;
const MAX_SMALL_N: usize = 62;

/// Encode a graph as a standard `graph6` ASCII string.
pub fn encode_graph6<B: Bits>(g: &Graph<B>) -> String {
    let n = g.n();

    let num_bits = n.saturating_mul(n.saturating_sub(1)) / 2;
    let payload_len = num_bits.div_ceil(6);
    let header_len = if n <= MAX_SMALL_N { 1 } else { 4 };
    let mut out = Vec::with_capacity(header_len + payload_len);

    if n <= MAX_SMALL_N {
        out.push(n as u8 + OFFSET);
    } else {
        out.push(126);
        out.push(((n >> 12) & 0x3f) as u8 + OFFSET);
        out.push(((n >> 6) & 0x3f) as u8 + OFFSET);
        out.push((n & 0x3f) as u8 + OFFSET);
    }

    let mut chunk = 0u8;
    let mut bit_pos = 0usize;
    for j in 1..n {
        for i in 0..j {
            chunk <<= 1;
            if g.has_edge(i, j) {
                chunk |= 1;
            }
            bit_pos += 1;
            if bit_pos == 6 {
                out.push(chunk + OFFSET);
                chunk = 0;
                bit_pos = 0;
            }
        }
    }
    if bit_pos > 0 {
        chunk <<= 6 - bit_pos;
        out.push(chunk + OFFSET);
    }

    // Safety: all emitted bytes are strictly within ASCII 63..=126.
    String::from_utf8(out).expect("graph6 output is pure ASCII")
}

/// Read the vertex count from a `graph6` string, checking every byte but not the payload length.
///
/// Trailing `\r` and `\n` characters are ignored.
pub fn graph6_vertex_count(s: &str) -> Result<usize, String> {
    split_header(s).map(|(n, _)| n)
}

/// Split a `graph6` string into its vertex count and payload bytes.
fn split_header(s: &str) -> Result<(usize, &[u8]), String> {
    let trimmed = s.trim_end_matches(&['\n', '\r'][..]);
    let bytes = trimmed.as_bytes();
    if bytes.is_empty() {
        return Err("empty graph6 string".to_string());
    }

    for (idx, &b) in bytes.iter().enumerate() {
        if !(OFFSET..=126).contains(&b) {
            return Err(format!(
                "invalid graph6 byte {b} at index {idx} (expected 63..=126)"
            ));
        }
    }

    if bytes[0] != 126 {
        return Ok(((bytes[0] - OFFSET) as usize, &bytes[1..]));
    }
    if bytes.len() < 4 {
        return Err("truncated extended graph6 header (expected 4 bytes)".to_string());
    }
    if bytes[1] == 126 {
        return Err(format!(
            "graph6 string has more than 258047 vertices: graphs are limited to {MAX_VERTICES}"
        ));
    }
    let n = (((bytes[1] - OFFSET) as usize) << 12)
        | (((bytes[2] - OFFSET) as usize) << 6)
        | ((bytes[3] - OFFSET) as usize);
    Ok((n, &bytes[4..]))
}

/// Decode a standard `graph6` ASCII string into a graph with at most `B::CAPACITY` vertices.
///
/// Trailing `\r` and `\n` characters are ignored. Validates the header, ASCII byte range
/// (`63..=126`), vertex count, and payload length.
pub fn decode_graph6<B: Bits>(s: &str) -> Result<Graph<B>, String> {
    let (n, payload) = split_header(s)?;
    if n > B::CAPACITY {
        return Err(format!(
            "graph6 vertex count n={n} exceeds this graph type's maximum ({})",
            B::CAPACITY
        ));
    }

    let num_bits = n.saturating_mul(n.saturating_sub(1)) / 2;
    let expected_len = num_bits.div_ceil(6);
    if payload.len() != expected_len {
        return Err(format!(
            "invalid graph6 payload length {} for n={n} (expected {expected_len})",
            payload.len()
        ));
    }

    let mut g = Graph::empty(n);
    let mut bit_idx = 0usize;
    for j in 1..n {
        for i in 0..j {
            let val = payload[bit_idx / 6] - OFFSET;
            let shift = 5 - (bit_idx % 6);
            if (val >> shift) & 1 == 1 {
                g.add_edge(i, j);
            }
            bit_idx += 1;
        }
    }

    Ok(g)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;
    use crate::graph::builders::Rng;

    #[test]
    fn canonical_known_graphs() {
        // Empty graph n=0
        let g0 = BitGraph::empty(0);
        assert_eq!(encode_graph6(&g0), "?");
        assert_eq!(decode_graph6("?").unwrap(), g0);
        assert_eq!(decode_graph6("?\n").unwrap(), g0);

        // K_1 (n=1)
        let g1 = BitGraph::empty(1);
        assert_eq!(encode_graph6(&g1), "@");
        assert_eq!(decode_graph6("@\r\n").unwrap(), g1);

        // K_4 (n=4)
        let mut k4 = BitGraph::empty(4);
        for u in 0..4 {
            for v in (u + 1)..4 {
                k4.add_edge(u, v);
            }
        }
        assert_eq!(encode_graph6(&k4), "C~");
        assert_eq!(decode_graph6("C~").unwrap(), k4);

        // C_5 (isomorphic labeling DUW)
        let c5 = decode_graph6::<u128>("DUW").unwrap();
        assert_eq!(c5.n(), 5);
        assert_eq!(c5.m(), 5);
        assert!(c5.is_connected());
        assert!(c5.degrees().into_iter().all(|d| d == 2));
        assert_eq!(c5.girth(), Some(5));
        assert_eq!(encode_graph6(&c5), "DUW");

        // Petersen graph (canonical IheA@GUAo)
        let pet = decode_graph6::<u128>("IheA@GUAo").unwrap();
        assert_eq!(pet.n(), 10);
        assert_eq!(pet.m(), 15);
        assert!(pet.is_connected());
        assert!(pet.degrees().into_iter().all(|d| d == 3));
        assert_eq!(pet.girth(), Some(5));
        assert_eq!(pet.diameter(), Some(2));
        assert_eq!(encode_graph6(&pet), "IheA@GUAo");
    }

    #[test]
    fn round_trip_small_and_large_headers() {
        let mut rng = Rng::new(2026);
        for &n in &[0usize, 1, 5, 10, 62, 63, 80, 128] {
            let mut g = BitGraph::empty(n);
            for u in 0..n {
                for v in (u + 1)..n {
                    if rng.next_f64() < 0.35 {
                        g.add_edge(u, v);
                    }
                }
            }
            let encoded = encode_graph6(&g);
            if n <= 62 {
                assert_ne!(encoded.as_bytes()[0], 126, "n={n} should use 1-byte header");
            } else {
                assert_eq!(encoded.as_bytes()[0], 126, "n={n} should use 4-byte header");
            }
            let decoded = decode_graph6(&encoded).expect("round-trip decode should succeed");
            assert_eq!(decoded, g, "round-trip mismatch for n={n}");
        }
    }

    #[test]
    fn rejects_invalid_inputs() {
        assert!(decode_graph6::<u128>("").is_err());
        assert!(decode_graph6::<u128>("\n").is_err());
        // Byte below 63
        assert!(decode_graph6::<u128>(">").is_err());
        // Truncated extended header
        assert!(decode_graph6::<u128>("~?").is_err());
        // Huge n prefix (~~)
        assert!(decode_graph6::<u128>("~~???").is_err());
        // n = 129 (> 128)
        let n = 129usize;
        let hdr = [
            126u8,
            ((n >> 12) & 0x3f) as u8 + OFFSET,
            ((n >> 6) & 0x3f) as u8 + OFFSET,
            (n & 0x3f) as u8 + OFFSET,
        ];
        let s = String::from_utf8(hdr.to_vec()).unwrap();
        assert!(decode_graph6::<u128>(&s).is_err());
        // Wrong payload length for K_4
        assert!(decode_graph6::<u128>("C").is_err());
        assert!(decode_graph6::<u128>("C~~").is_err());
    }
}
