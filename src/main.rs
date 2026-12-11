use std::io;
fn main() {
    if let Err(error) = modalowl::protocol::run(io::stdin().lock(), io::stdout().lock()) {
        eprintln!("modalowl: {error}");
        std::process::exit(2);
    }
}
