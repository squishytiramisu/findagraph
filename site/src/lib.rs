//! Lists every result of findagraph, and writes the pages about them.
//!
//! `lists` writes the parts of `README.md` and `results/README.md` that name results, and the list of
//! open problems. `pages` writes the site. Both read the same [`catalog::Catalog`] and [`problems::Problems`].

pub mod catalog;
pub mod lean;
pub mod lists;
pub mod markdown;
pub mod pages;
pub mod problems;

use std::path::Path;

pub const REPOSITORY: &str = "https://github.com/squishytiramisu/findagraph";
pub const SITE: &str = "https://squishytiramisu.github.io/findagraph/";
pub const AUTHOR: &str = "squishytiramisu";

/// A file of the repository, with Unix line ends.
pub fn read(root: &Path, file: &str) -> String {
    std::fs::read_to_string(root.join(file))
        .unwrap_or_else(|e| panic!("{file}: {e}"))
        .replace("\r\n", "\n")
}
