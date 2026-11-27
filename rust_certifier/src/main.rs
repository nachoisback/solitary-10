mod arith;
mod bigint;
mod cert_export;
mod certifier;
mod graph_solver;
mod hunter;

use std::path::Path;

use arith::{large_prime_stats, PrimeTable};
use cert_export::{export_lean_certificate, export_lean_magnitude_certificates};
use certifier::{
    run_certify_magnitude, run_certify_report, run_certify_single,
    run_certify_single_with_checkpoint,
};
use graph_solver::run_closed_graph_solver;
use hunter::{run_friend_hunter, run_sanity_tests};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let table = PrimeTable::new(4_000_000);

    if args.len() <= 1 {
        println!("Usage: solitary10 [--test-sanity] [--certify-omega K] [--certify-omega-single K [--checkpoint PATH] [--resume]] [--certify-magnitude EXP10 MIN_OMEGA MAX_OMEGA] [--export-lean-cert K OUT] [--hunt-friends] [--solve-closed-graph]");
        return;
    }

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--test-sanity" => {
                let ok = run_sanity_tests(&table);
                assert!(ok, "Sanity tests failed");
            }
            "--certify-omega" => {
                i += 1;
                let k: usize = args
                    .get(i)
                    .expect("missing K after --certify-omega")
                    .parse()
                    .expect("invalid K");
                let grand = run_certify_report(k, &table);
                let (lp_cert, lp_unproved) = large_prime_stats();
                println!(
                    "SUMMARY omega <= {}: total_nodes={}, uncertified_leaves={}, solutions_found={}, large_primes_lucas_certified={}, large_primes_unproved={}",
                    k, grand.nodes_visited, grand.uncertified_leaves, grand.solutions_found, lp_cert, lp_unproved
                );
                assert_eq!(
                    grand.uncertified_leaves, 0,
                    "Certification had uncertified leaves!"
                );
                assert_eq!(
                    lp_unproved, 0,
                    "Certification encountered unproved >SW_LIMIT primes!"
                );
            }
            "--certify-omega-single" => {
                i += 1;
                let k: usize = args
                    .get(i)
                    .expect("missing K after --certify-omega-single")
                    .parse()
                    .expect("invalid K");
                let mut ckpt_path: Option<String> = None;
                let mut resume = false;
                while i + 1 < args.len() {
                    if args[i + 1] == "--checkpoint" {
                        i += 2;
                        ckpt_path = Some(
                            args.get(i)
                                .expect("missing PATH after --checkpoint")
                                .clone(),
                        );
                    } else if args[i + 1] == "--resume" {
                        i += 1;
                        resume = true;
                    } else {
                        break;
                    }
                }
                let st = if let Some(ref p) = ckpt_path {
                    run_certify_single_with_checkpoint(k, Path::new(p), resume, &table)
                } else {
                    run_certify_single(k, &table)
                };
                let (lp_cert, lp_unproved) = large_prime_stats();
                println!(
                    "SUMMARY omega == {}: total_nodes={}, uncertified_leaves={}, solutions_found={}, large_primes_lucas_certified={}, large_primes_unproved={}",
                    k, st.nodes_visited, st.uncertified_leaves, st.solutions_found, lp_cert, lp_unproved
                );
                assert_eq!(
                    st.uncertified_leaves, 0,
                    "Certification had uncertified leaves!"
                );
                assert_eq!(
                    lp_unproved, 0,
                    "Certification encountered unproved >SW_LIMIT primes!"
                );
            }
            "--certify-magnitude" => {
                i += 1;
                let exp10: u32 = args
                    .get(i)
                    .expect("missing EXP10 after --certify-magnitude")
                    .parse()
                    .expect("invalid EXP10");
                let min_omega: usize = args
                    .get(i + 1)
                    .and_then(|s| s.parse().ok())
                    .map(|v| {
                        i += 1;
                        v
                    })
                    .unwrap_or(11);
                let max_omega: usize = args
                    .get(i + 1)
                    .and_then(|s| s.parse().ok())
                    .map(|v| {
                        i += 1;
                        v
                    })
                    .unwrap_or(14);
                let st = run_certify_magnitude(exp10, min_omega, max_omega, &table);
                let (lp_cert, lp_unproved) = large_prime_stats();
                println!(
                    "SUMMARY magnitude <= 10^{} (omega={}..={}): total_nodes={}, pruned_magnitude={}, uncertified_leaves={}, solutions_found={}, large_primes_lucas_certified={}, large_primes_unproved={}",
                    exp10, min_omega, max_omega, st.nodes_visited, st.pruned_magnitude, st.uncertified_leaves, st.solutions_found, lp_cert, lp_unproved
                );
                assert_eq!(
                    st.uncertified_leaves, 0,
                    "Magnitude certification had uncertified leaves!"
                );
                assert_eq!(
                    lp_unproved, 0,
                    "Magnitude certification encountered unproved >SW_LIMIT primes!"
                );
            }
            "--hunt-friends" => {
                run_friend_hunter(&table);
            }
            "--solve-closed-graph" => {
                run_closed_graph_solver(&table);
            }
            "--export-lean-cert" => {
                i += 1;
                let k: usize = args
                    .get(i)
                    .expect("missing K after --export-lean-cert")
                    .parse()
                    .expect("invalid K");
                i += 1;
                let out_path = args
                    .get(i)
                    .expect("missing output path after --export-lean-cert K");
                let total_nodes = export_lean_certificate(k, out_path, &table);
                println!("EXPORT_LEAN_CERT omega={} nodes={}", k, total_nodes);
            }
            "--export-lean-mag" => {
                i += 1;
                let exp10: u32 = args
                    .get(i)
                    .expect("missing EXP10 after --export-lean-mag")
                    .parse()
                    .expect("invalid EXP10");
                i += 1;
                let min_omega: usize = args
                    .get(i)
                    .expect("missing MIN_OMEGA")
                    .parse()
                    .expect("invalid MIN_OMEGA");
                i += 1;
                let max_omega: usize = args
                    .get(i)
                    .expect("missing MAX_OMEGA")
                    .parse()
                    .expect("invalid MAX_OMEGA");
                i += 1;
                let out_dir = args
                    .get(i)
                    .expect("missing OUT_DIR after MAX_OMEGA");
                let (nodes, shards) = export_lean_magnitude_certificates(
                    exp10,
                    min_omega,
                    max_omega,
                    out_dir,
                    &table,
                );
                println!(
                    "EXPORT_LEAN_MAG exp10={} omega={}..={} nodes={} shards={}",
                    exp10, min_omega, max_omega, nodes, shards
                );
            }
            other => {
                panic!("Unknown flag: {}", other);
            }
        }
        i += 1;
    }
}
