use findagraph_site::{catalog::Catalog, lists, pages, problems::Problems};
use std::path::Path;
use std::process::{Command, ExitCode};

const USAGE: &str =
    "usage: findagraph-site lists           write the lists of results and open problems
       findagraph-site pages FOLDER    write the site to a new folder";

fn main() -> ExitCode {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the repository");
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["lists"] => {
            let catalog = Catalog::read(root);
            for (file, text) in lists::write(root, &catalog, &Problems::read(root, &catalog)) {
                std::fs::write(root.join(file), text).expect("a file that can be written");
                println!("wrote {file}");
            }
            ExitCode::SUCCESS
        }
        ["pages", folder] => {
            let folder = Path::new(folder);
            let commit = Command::new("git")
                .args(["rev-parse", "HEAD"])
                .current_dir(root)
                .output();
            let commit = commit
                .ok()
                .filter(|o| o.status.success())
                .and_then(|o| String::from_utf8(o.stdout).ok());
            let commit = commit.map_or("main".to_string(), |c| c.trim().to_string());
            let catalog = Catalog::read(root);
            let files = pages::write(root, &catalog, &Problems::read(root, &catalog), &commit);
            for source in ["web", "site/static"] {
                let target = if source == "web" {
                    folder.to_path_buf()
                } else {
                    folder.join("results")
                };
                std::fs::create_dir_all(&target).expect("a folder that can be made");
                for file in std::fs::read_dir(root.join(source)).expect("a folder of the site") {
                    let file = file.expect("a file");
                    std::fs::copy(file.path(), target.join(file.file_name())).expect("a copy");
                }
            }
            println!("{} pages and files", files.len());
            for (file, text) in files {
                let file = folder.join(file);
                std::fs::create_dir_all(file.parent().expect("a folder"))
                    .expect("a folder that can be made");
                std::fs::write(file, text).expect("a file that can be written");
            }
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("{USAGE}");
            ExitCode::FAILURE
        }
    }
}
