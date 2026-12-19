use dispatch::{Broker, Command, Receipt};
use std::process::ExitCode;

fn main() -> ExitCode {
    let commands: Option<Vec<_>> = std::env::args_os()
        .skip(1)
        .map(|word| Command::parse(word.to_str()?))
        .collect();
    let Some(commands) = commands else {
        eprintln!("usage: dispatch [put:ID|ok|fail|replay] ...");
        return ExitCode::from(2);
    };

    let mut broker = Broker::new();
    for receipt in broker.run(&commands) {
        match receipt {
            Receipt::Queued(id) => println!("queued {id}"),
            Receipt::Delivered(id, n) => println!("delivered {id} attempt={n}"),
            Receipt::Retry(id, n) => println!("retry {id} failed_attempt={n}"),
            Receipt::Parked(id) => println!("parked {id}"),
            Receipt::Restored(id) => println!("restored {id}"),
            Receipt::Idle => println!("idle"),
            Receipt::NoDead => println!("no-dead"),
        }
    }
    print!("ready");
    for (id, attempt) in broker.ready() {
        print!(" {id}@{attempt}");
    }
    print!("\ndead");
    for id in broker.dead() {
        print!(" {id}");
    }
    print!("\ndone");
    for id in broker.done() {
        print!(" {id}");
    }
    println!();
    ExitCode::SUCCESS
}
