use byterange::{Request, decimal};
use std::process::ExitCode;

fn arguments() -> Option<(u64, Request)> {
    let mut args = std::env::args_os().skip(1);
    let size = decimal(args.next()?.to_str()?)?;
    let request = Request::parse(args.next()?.to_str()?)?;
    args.next().is_none().then_some((size, request))
}

fn main() -> ExitCode {
    let Some((size, request)) = arguments() else {
        eprintln!("usage: byterange SIZE bytes=FIRST-LAST|bytes=FIRST-|bytes=-COUNT");
        return ExitCode::from(2);
    };
    match request.resolve(size) {
        Some(s) => println!(
            "206 bytes {}-{}/{} length={}",
            s.first(),
            s.last(),
            s.size(),
            s.count()
        ),
        None if size == 0 && matches!(request, Request::Suffix(n) if n > 0) => {
            println!("200 length=0")
        }
        None => println!("416 bytes */{size}"),
    }
    ExitCode::SUCCESS
}
