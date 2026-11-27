# Solitary 10 Formalization and Certification Project

**Author:** Daniele Serini

> **Status:** The Solitary 10 conjecture ($\forall N \neq 10,\ 5\sigma(N) \neq 9N$) remains **open**. This repository provides formally verified lower bounds in Lean 4 and high-performance unconditional computational bounds in Rust.

## Summary of Verified Results

| Contribution | Proven Bound | Verification Basis |
| :--- | :--- | :--- |
| **Lean 4 Formalization (`lean/`)** | $\omega(N) \ge 8$, $N \ge 1.608 \times 10^{20}$ | Standalone Lean `v4.36.0` kernel (`0 sorry`, `0 native_decide`, standard axioms only) |
| **Rust $\omega$-Certification (`rust_certifier/`)** | $\omega(N) \ge 10$ (excludes $\omega \le 9$) | Pure-`std` 12-core Rust (`3.763 s`, `579,702` nodes, `0` uncertified leaves) |
| **Rust Magnitude Record (`rust_certifier/`)** | $N > 10^{57}$ | Excludes $N \le 10^{57}$ for $\omega \in [10, 18]$ (`10.556 s`) + analytic $\omega \ge 19$ tail (`14.319 s` total) |
| **Python Independent Audits (`analysis/`)** | 100% numeric & BibTeX alignment | Exact integer / `Fraction` cross-checks of Lean, Rust, and [`paper/main.tex`](paper/main.tex) |

Full details and methodology are in [`paper/main.pdf`](paper/main.pdf) and [`REPORT.md`](REPORT.md).

## One-Click Reproduction

Missing toolchains (Rust `cargo`/`rustup` and Lean 4 `lake`/`elan`) are detected and installed automatically when using the launchers or `--install`.

- **Windows:** double-click `run_windows.bat`
- **macOS:** double-click `run_macos.command` (or run `chmod +x run_unix.sh run_macos.command && ./run_unix.sh`)
- **Linux:** run `chmod +x run_unix.sh && ./run_unix.sh`
- **Any OS (CLI):**
  ```bash
  # Use already-installed toolchains:
  python3 reproduce.py        # or: py reproduce.py (Windows)

  # Auto-install missing Rust/Lean toolchains and run everything:
  python3 reproduce.py --install
  ```

Optional flags: `--skip-lean`, `--skip-rust`, `--skip-audit`, `--pause`.

## Repository Structure

```text
.
├── reproduce.py              # Cross-platform build, certification & audit runner
├── run_windows.bat           # Windows one-click launcher
├── run_macos.command         # macOS one-click launcher
├── run_unix.sh               # Linux/macOS launcher
├── lean/                     # Standalone Lean 4 (v4.36.0) formal proofs & certificates
├── rust_certifier/           # Zero-dependency Rust certifier & closed-graph solver
├── analysis/                 # Exact-arithmetic verification & manuscript audit scripts
├── paper/                    # LaTeX source (main.tex, references.bib) & compiled main.pdf
├── results/                  # Reference certification logs and checkpoints
├── REPORT.md                 # Technical summary of results
└── REVIEWS.md                # Literature & verification review notes
```

## AI Assistance Disclosure

Daniele Serini conceived the project, directed the mathematical and software architecture, and verified all outputs. AI coding and reasoning assistants were used as engineering productivity tools during Lean 4 formalization, Rust performance tuning, and manuscript editing; all mathematical claims are verified independently by the Lean 4 kernel (`0 sorry`, `0 native_decide`) and reproducible Rust/Python runs (`reproduce.py`).
