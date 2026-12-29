//! Search over the results of findagraph.
//!
//! The index is a text with one record per line and tabs between the fields, which the generator of
//! the site writes. A query is a list of words. A record matches if it contains each of them, or a
//! word that starts with it, or one with a small spelling mistake. Greek letters can be typed or
//! spelled out, and accents do not matter, so `erdos` finds Erdős and `gamma` finds γ.
//!
//! `is:lean` and similar words restrict the search to records with that tag.

use std::collections::HashMap;

/// Fields of a record that the search reads, with their weights. The fields between them are only
/// for display.
const LABEL: usize = 1;
const TITLE: usize = 3;
const TAGS: usize = 6;
const WEIGHTS: [(usize, f32); 5] = [(LABEL, 12.0), (TITLE, 6.0), (4, 2.5), (7, 4.0), (8, 1.0)];
/// Number of fields: kind, label, address, title, summary, badge, tags, keywords, text.
pub const FIELDS: usize = 9;

struct Record {
    tags: Vec<String>,
    /// Better-known or more important kinds of records come first among equal matches.
    rank: f32,
}

/// An index, ready to be searched.
pub struct Index {
    records: Vec<Record>,
    /// For each word, the records that contain it, with the largest weight of a field that does.
    words: HashMap<String, Vec<(u32, f32)>>,
}

/// The Latin name of a Greek letter.
fn greek(c: char) -> Option<&'static str> {
    Some(match c {
        'α' => "alpha",
        'β' => "beta",
        'γ' | 'Γ' => "gamma",
        'δ' | 'Δ' => "delta",
        'ε' => "epsilon",
        'θ' | 'ϑ' | 'Θ' => "theta",
        'κ' => "kappa",
        'λ' => "lambda",
        'μ' => "mu",
        'ν' => "nu",
        'π' => "pi",
        'ρ' => "rho",
        'σ' | 'Σ' => "sigma",
        'τ' => "tau",
        'χ' => "chi",
        'ω' => "omega",
        _ => return None,
    })
}

/// A letter without its accent, in lower case. Subscript digits become digits.
fn plain(c: char) -> char {
    match c {
        'á' | 'à' | 'â' | 'ä' | 'ã' | 'å' | 'ā' | 'ă' | 'Á' | 'Ä' | 'Å' => 'a',
        'ç' | 'č' | 'ć' | 'Č' | 'Ć' => 'c',
        'ď' => 'd',
        'é' | 'è' | 'ê' | 'ë' | 'ě' | 'É' => 'e',
        'ğ' => 'g',
        'í' | 'ì' | 'î' | 'ï' | 'ı' => 'i',
        'ł' | 'Ł' | 'ľ' => 'l',
        'ñ' | 'ń' | 'ň' => 'n',
        'ó' | 'ò' | 'ô' | 'ö' | 'õ' | 'ő' | 'ø' | 'Ö' | 'Ó' => 'o',
        'ř' => 'r',
        'š' | 'ś' | 'ş' | 'Š' => 's',
        'ť' => 't',
        'ú' | 'ù' | 'û' | 'ü' | 'ű' | 'ů' | 'Ü' => 'u',
        'ý' => 'y',
        'ž' | 'ź' | 'ż' | 'Ž' => 'z',
        '₀'..='₉' => char::from(b'0' + (c as u32 - '₀' as u32) as u8),
        'ₙ' => 'n',
        _ => c.to_ascii_lowercase(),
    }
}

/// The words of a text, in the form in which they are compared.
pub fn words(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut word = String::new();
    let mut end = |word: &mut String| {
        if !word.is_empty() {
            words.push(std::mem::take(word));
        }
    };
    for c in text.chars() {
        if let Some(name) = greek(c) {
            // `γ_t` and `αχ` are several symbols.
            end(&mut word);
            word.push_str(name);
            end(&mut word);
        } else {
            let c = plain(c);
            if c.is_ascii_alphanumeric() {
                word.push(c);
            } else if c != '\'' && c != '’' {
                end(&mut word);
            }
        }
    }
    end(&mut word);
    words
}

/// Whether one letter was added, left out, changed or swapped with its neighbor at most `limit` times.
fn close(a: &str, b: &str, limit: usize) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len().abs_diff(b.len()) > limit {
        return false;
    }
    let mut before: Vec<usize> = Vec::new();
    let mut last: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut row = vec![i; b.len() + 1];
        for j in 1..=b.len() {
            row[j] = (last[j] + 1)
                .min(row[j - 1] + 1)
                .min(last[j - 1] + usize::from(a[i - 1] != b[j - 1]));
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                row[j] = row[j].min(before[j - 2] + 1);
            }
        }
        before = std::mem::replace(&mut last, row);
    }
    last[b.len()] <= limit
}

impl Index {
    /// Reads an index. Lines with too few fields are kept, so that positions stay line numbers.
    pub fn new(text: &str) -> Index {
        let mut index = Index {
            records: Vec::new(),
            words: HashMap::new(),
        };
        for (i, line) in text.lines().enumerate() {
            let fields: Vec<&str> = line.split('\t').collect();
            let field = |f: usize| fields.get(f).copied().unwrap_or("");
            let mut best: HashMap<String, f32> = HashMap::new();
            for (f, weight) in WEIGHTS {
                for word in words(field(f)) {
                    let entry = best.entry(word).or_insert(0.0);
                    *entry = entry.max(weight);
                }
            }
            for (word, weight) in best {
                index
                    .words
                    .entry(word)
                    .or_default()
                    .push((i as u32, weight));
            }
            let rank = match field(0) {
                "best" => 1.5,
                "result" => 1.25,
                "document" => 1.1,
                "lean" => 0.6,
                _ => 1.0,
            };
            index.records.push(Record {
                tags: field(TAGS).split(' ').map(String::from).collect(),
                rank,
            });
        }
        index
    }

    /// Score of every record for one word of the query.
    fn scores(&self, word: &str, last: bool) -> HashMap<u32, f32> {
        let mut scores = HashMap::new();
        let mut add = |quality: f32, entries: &[(u32, f32)]| {
            // Rare words say more.
            let rarity = (1.0 + self.records.len() as f32 / entries.len() as f32).ln();
            for &(record, weight) in entries {
                let score: &mut f32 = scores.entry(record).or_insert(0.0);
                *score = score.max(quality * weight * rarity);
            }
        };
        if let Some(entries) = self.words.get(word) {
            add(1.0, entries);
        }
        // The last word may be unfinished. Others can still be a stem, as in "matching" for "matchings".
        if word.len() >= if last { 1 } else { 4 } && !word.bytes().all(|b| b.is_ascii_digit()) {
            for (other, entries) in &self.words {
                if other.len() > word.len() && other.starts_with(word) {
                    add(0.6, entries);
                }
            }
        }
        if scores.is_empty() && word.len() >= 4 {
            let limit = if word.len() >= 8 { 2 } else { 1 };
            for (other, entries) in &self.words {
                let start = other.get(..word.len()).unwrap_or(other);
                if other.len() >= 4 && (close(word, other, limit) || last && close(word, start, 1))
                {
                    let mut add = |quality: f32| {
                        for &(record, weight) in entries {
                            let score = scores.entry(record).or_insert(0.0);
                            *score = score.max(quality * weight);
                        }
                    };
                    add(0.5);
                }
            }
        }
        scores
    }

    /// Positions of the records that match, best first.
    pub fn search(&self, query: &str) -> Vec<u32> {
        let mut tags = Vec::new();
        let mut text = String::new();
        for part in query.split_whitespace() {
            match part.strip_prefix("is:") {
                Some(tag) => tags.push(tag.to_lowercase()),
                None => {
                    text.push_str(part);
                    text.push(' ');
                }
            }
        }
        let tagged = |i: u32| {
            tags.iter()
                .all(|t| self.records[i as usize].tags.contains(t))
        };
        let query = words(&text);
        if query.is_empty() {
            return if tags.is_empty() {
                Vec::new()
            } else {
                (0..self.records.len() as u32)
                    .filter(|&i| tagged(i))
                    .collect()
            };
        }
        let mut total: HashMap<u32, (usize, f32)> = HashMap::new();
        for (i, word) in query.iter().enumerate() {
            for (record, score) in self.scores(word, i + 1 == query.len()) {
                let entry = total.entry(record).or_insert((0, 0.0));
                entry.0 += 1;
                entry.1 += score;
            }
        }
        // All words must occur. If no record has them all, those with the most words are shown.
        let most = total
            .iter()
            .filter(|(&i, _)| tagged(i))
            .map(|(_, t)| t.0)
            .max()
            .unwrap_or(0);
        let mut found: Vec<(u32, f32)> = total
            .into_iter()
            .filter(|&(i, (count, _))| count == most && tagged(i))
            .map(|(i, (_, score))| (i, score * self.records[i as usize].rank))
            .collect();
        found.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
        found.into_iter().map(|(i, _)| i).collect()
    }
}

/// The functions that the page calls. It writes text to memory from [`allocate`].
#[cfg(target_arch = "wasm32")]
mod page {
    use super::Index;
    use std::cell::RefCell;

    thread_local! {
        static INDEX: RefCell<Option<Index>> = const { RefCell::new(None) };
        static FOUND: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    }

    /// Memory for a text of `len` bytes. [`load`] and [`search`] free it.
    #[no_mangle]
    pub extern "C" fn allocate(len: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; len].into_boxed_slice()) as *mut u8
    }

    /// # Safety
    /// `text` must come from [`allocate`] with the same `len`, and is not used again.
    unsafe fn take(text: *mut u8, len: usize) -> String {
        let bytes = Box::from_raw(std::ptr::slice_from_raw_parts_mut(text, len));
        String::from_utf8_lossy(&bytes).into_owned()
    }

    /// Reads the index.
    ///
    /// # Safety
    /// See [`take`].
    #[no_mangle]
    pub unsafe extern "C" fn load(text: *mut u8, len: usize) {
        let index = Index::new(&take(text, len));
        INDEX.with(|i| *i.borrow_mut() = Some(index));
    }

    /// Searches, and returns the number of matches. Their line numbers are at [`found`].
    ///
    /// # Safety
    /// See [`take`].
    #[no_mangle]
    pub unsafe extern "C" fn search(text: *mut u8, len: usize) -> usize {
        let query = take(text, len);
        let found = INDEX.with(|i| {
            i.borrow()
                .as_ref()
                .map(|i| i.search(&query))
                .unwrap_or_default()
        });
        FOUND.with(|f| {
            *f.borrow_mut() = found;
            f.borrow().len()
        })
    }

    /// The line numbers that the last search found.
    #[no_mangle]
    pub extern "C" fn found() -> *const u32 {
        FOUND.with(|f| f.borrow().as_ptr())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn index() -> Index {
        Index::new(concat!(
            "result\tI7\t\tImpossible: an odd degree sum\t\t\tpaper\tErdős and Gallai\tHandshake\n",
            "best\tT1\t\tBerge-Fulkerson conjecture\tNo Petersen graph\t\tlean new\tperfect matching\t\n",
            "result\tI92\t\tγ < n/(Δ+1)\t\t\tpaper\tdomination number\tdominates\n",
            "lean\tn_γ\t\tn_γ\t\t\tlean\t\tdomination\n",
        ))
    }

    #[test]
    fn words_ignore_accents_and_spell_greek() {
        assert_eq!(
            words("Erdős–Gallai, γ_t ≤ 2αχ′"),
            ["erdos", "gallai", "gamma", "t", "2", "alpha", "chi"]
        );
    }

    #[test]
    fn finds_words_starts_mistakes_and_symbols() {
        let index = index();
        assert_eq!(index.search("petersen"), [1]);
        assert_eq!(index.search("peters"), [1]);
        assert_eq!(index.search("petrsen graph"), [1]);
        assert_eq!(index.search("erdos"), [0]);
        assert_eq!(index.search("γ")[0], 2);
        assert_eq!(index.search("gamma")[0], 2);
        assert_eq!(index.search("domination"), [2, 3]);
        assert_eq!(index.search("i92"), [2]);
        assert_eq!(index.search("zzzzzz"), [0u32; 0]);
        assert_eq!(index.search(""), [0u32; 0]);
    }

    #[test]
    fn tags_restrict() {
        let index = index();
        assert_eq!(index.search("is:lean"), [1, 3]);
        assert_eq!(index.search("is:lean is:new"), [1]);
        assert_eq!(index.search("is:lean domination"), [3]);
    }
}
