#!/usr/bin/env python3
"""
Cross-platform one-click reproduction script for the Solitary 10 project.

Detects OS/architecture, optionally installs missing Rust (rustup/cargo) and
Lean 4 (elan/lake) toolchains, builds and verifies the Lean 4 kernel proof,
runs Rust release tests and certifications (omega <= 9 and N > 10^57), and
executes independent Python arithmetic and manuscript audits.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request


REPO_ROOT = Path(__file__).resolve().parent
LEAN_DIR = REPO_ROOT / "lean"
RUST_DIR = REPO_ROOT / "rust_certifier"
VERIFY_SCRIPT = REPO_ROOT / "analysis" / "verify_and_audit.py"
AUDIT_SCRIPT = REPO_ROOT / "analysis" / "audit_paper.py"


@dataclass
class StepResult:
    name: str
    status: str  # PASS | FAIL | SKIP
    duration_s: float
    detail: str = ""


def build_env() -> dict[str, str]:
    """Return a working environment with standard Rust/Lean bin paths prepended."""
    env = os.environ.copy()
    env.setdefault("PYTHONUTF8", "1")
    env.setdefault("PYTHONIOENCODING", "utf-8:replace")
    home = Path.home()
    candidates = [
        Path(env["CARGO_HOME"]) / "bin" if env.get("CARGO_HOME") else home / ".cargo" / "bin",
        Path(env["ELAN_HOME"]) / "bin" if env.get("ELAN_HOME") else home / ".elan" / "bin",
    ]
    existing_parts = [p for p in env.get("PATH", "").split(os.pathsep) if p]
    prepend = [str(c) for c in candidates if c.is_dir() and str(c) not in existing_parts]
    if prepend:
        env["PATH"] = os.pathsep.join(prepend + existing_parts)
    return env


def find_tool(name: str, env: dict[str, str]) -> str | None:
    return shutil.which(name, path=env.get("PATH"))


def download_file(url: str, dest: Path) -> None:
    print(f"Downloading {url} -> {dest.name} ...")
    req = urllib.request.Request(url, headers={"User-Agent": "solitary10-reproduce/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp, dest.open("wb") as out:
        shutil.copyfileobj(resp, out)


def confirm_install(tool_label: str, auto_install: bool) -> bool:
    if auto_install:
        return True
    if not sys.stdin.isatty():
        return False
    try:
        answer = input(f"{tool_label} was not found on PATH. Install it now? [y/N]: ").strip().lower()
    except EOFError:
        return False
    return answer in {"y", "yes"}


def install_rust(env: dict[str, str]) -> bool:
    system = platform.system()
    machine = platform.machine().lower()
    print("\n==> Installing Rust toolchain via rustup...")
    if system == "Windows":
        winget = find_tool("winget", env)
        if winget:
            rc = subprocess.run(
                [
                    winget,
                    "install",
                    "-e",
                    "--id",
                    "Rustlang.Rustup",
                    "--accept-package-agreements",
                    "--accept-source-agreements",
                ],
                env=env,
            ).returncode
            env.update(build_env())
            if rc == 0 and find_tool("cargo", env):
                return True
            print("winget did not place cargo on PATH; falling back to rustup-init.exe...")

        arch = "aarch64" if machine in {"arm64", "aarch64"} else "x86_64"
        url = f"https://win.rustup.rs/{arch}"
        with tempfile.TemporaryDirectory() as tmpdir:
            installer = Path(tmpdir) / "rustup-init.exe"
            download_file(url, installer)
            rc = subprocess.run(
                [str(installer), "-y", "--default-toolchain", "stable"],
                env=env,
            ).returncode
            return rc == 0

    with tempfile.TemporaryDirectory() as tmpdir:
        installer = Path(tmpdir) / "rustup-init.sh"
        download_file("https://sh.rustup.rs", installer)
        installer.chmod(0o755)
        rc = subprocess.run(
            ["sh", str(installer), "-y", "--no-modify-path"],
            env=env,
        ).returncode
        return rc == 0


def install_elan(env: dict[str, str]) -> bool:
    system = platform.system()
    print("\n==> Installing Lean 4 toolchain manager (elan)...")
    if system == "Windows":
        ps = find_tool("powershell", env) or find_tool("pwsh", env)
        if not ps:
            print("ERROR: PowerShell is required to install elan on Windows.", file=sys.stderr)
            return False
        with tempfile.TemporaryDirectory() as tmpdir:
            installer = Path(tmpdir) / "elan-init.ps1"
            download_file("https://elan.lean-lang.org/elan-init.ps1", installer)
            rc = subprocess.run(
                [ps, "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(installer), "-y", "--default-toolchain", "none"],
                env=env,
            ).returncode
            return rc == 0

    with tempfile.TemporaryDirectory() as tmpdir:
        installer = Path(tmpdir) / "elan-init.sh"
        download_file("https://elan.lean-lang.org/elan-init.sh", installer)
        installer.chmod(0o755)
        rc = subprocess.run(
            ["sh", str(installer), "-y", "--default-toolchain", "none"],
            env=env,
        ).returncode
        return rc == 0


def ensure_toolchain(
    tool_bin: str,
    label: str,
    install_fn,
    manual_hint: str,
    auto_install: bool,
    env: dict[str, str],
) -> tuple[bool, dict[str, str]]:
    if find_tool(tool_bin, env):
        return True, env
    if not confirm_install(label, auto_install):
        print(f"ERROR: Missing required tool '{tool_bin}' ({label}).", file=sys.stderr)
        print(f"Install manually ({manual_hint}) or re-run with --install.", file=sys.stderr)
        return False, env
    ok = install_fn(env)
    env = build_env()
    if not ok or not find_tool(tool_bin, env):
        print(f"ERROR: Failed to install {label} (check network/permissions or install via {manual_hint}).", file=sys.stderr)
        return False, env
    return True, env


def run_cmd_stream(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
) -> tuple[int, str]:
    """Execute a command, streaming combined stdout/stderr live while capturing it."""
    print(f"$ {' '.join(cmd)}  (cwd={cwd})")
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        bufsize=1,
    )
    chunks: list[str] = []
    assert proc.stdout is not None
    for line in proc.stdout:
        sys.stdout.write(line)
        chunks.append(line)
    rc = proc.wait()
    return rc, "".join(chunks)


def print_banner(title: str) -> None:
    bar = "=" * 72
    print(f"\n{bar}\n{title}\n{bar}")


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="replace")

    parser = argparse.ArgumentParser(
        description="Reproduce all Lean 4 proofs, Rust certifications, and Python audits for Solitary 10."
    )
    parser.add_argument(
        "--install",
        action="store_true",
        help="Automatically install missing Rust (cargo/rustup) and Lean 4 (lake/elan) toolchains.",
    )
    parser.add_argument("--skip-lean", action="store_true", help="Skip the Lean 4 kernel build.")
    parser.add_argument("--skip-rust", action="store_true", help="Skip Rust tests, build, and certifications.")
    parser.add_argument("--skip-audit", action="store_true", help="Skip Python arithmetic and paper audits.")
    parser.add_argument("--pause", action="store_true", help="Wait for Enter before exiting.")
    args = parser.parse_args()

    results: list[StepResult] = []
    env = build_env()

    print_banner(
        f"Solitary 10 Reproducibility Suite | OS={platform.system()} ({platform.machine()}) | Python={platform.python_version()}"
    )

    try:
        # Step 1: Ensure required toolchains exist
        if not args.skip_lean:
            ok, env = ensure_toolchain(
                "lake",
                "Lean 4 (elan/lake)",
                install_elan,
                "https://elan.lean-lang.org/",
                args.install,
                env,
            )
            if not ok:
                results.append(StepResult("Toolchain: Lean 4 (lake)", "FAIL", 0.0, "lake not found"))
                return _finish(results, args.pause)

        if not args.skip_rust:
            ok, env = ensure_toolchain(
                "cargo",
                "Rust (rustup/cargo)",
                install_rust,
                "https://rustup.rs/",
                args.install,
                env,
            )
            if not ok:
                results.append(StepResult("Toolchain: Rust (cargo)", "FAIL", 0.0, "cargo not found"))
                return _finish(results, args.pause)

        # Step 2: Lean 4 Kernel Proof
        if args.skip_lean:
            results.append(StepResult("Lean 4 kernel build", "SKIP", 0.0))
        else:
            print_banner("Step 1/5: Lean 4 Kernel Proof (lake build)")
            t0 = time.perf_counter()
            lake_bin = find_tool("lake", env) or "lake"
            rc, _ = run_cmd_stream([lake_bin, "build"], LEAN_DIR, env)
            dt = time.perf_counter() - t0
            results.append(
                StepResult("Lean 4 kernel build", "PASS" if rc == 0 else "FAIL", dt, f"exit={rc}")
            )

        # Step 3-5: Rust Release Tests, Build, omega <= 9, and N > 10^57
        if args.skip_rust:
            results.append(StepResult("Rust release test & build", "SKIP", 0.0))
            results.append(StepResult("Rust certify omega <= 9", "SKIP", 0.0))
            results.append(StepResult("Rust certify N > 10^57", "SKIP", 0.0))
        else:
            cargo_bin = find_tool("cargo", env) or "cargo"
            rust_env = env.copy()
            rust_env["RUSTFLAGS"] = "-D warnings"

            print_banner("Step 2/5: Rust Release Tests & Binary Build (-D warnings)")
            t0 = time.perf_counter()
            rc_test, _ = run_cmd_stream([cargo_bin, "test", "--release"], RUST_DIR, rust_env)
            rc_build = 0
            if rc_test == 0:
                rc_build, _ = run_cmd_stream([cargo_bin, "build", "--release"], RUST_DIR, rust_env)
            dt = time.perf_counter() - t0
            rust_ok = rc_test == 0 and rc_build == 0
            results.append(
                StepResult(
                    "Rust release test & build",
                    "PASS" if rust_ok else "FAIL",
                    dt,
                    f"test={rc_test}, build={rc_build}",
                )
            )

            exe_name = "solitary10.exe" if platform.system() == "Windows" else "solitary10"
            binary = RUST_DIR / "target" / "release" / exe_name

            if not rust_ok or not binary.is_file():
                results.append(StepResult("Rust certify omega <= 9", "FAIL", 0.0, "binary unavailable"))
                results.append(StepResult("Rust certify N > 10^57", "FAIL", 0.0, "binary unavailable"))
            else:
                required_markers = [
                    "uncertified_leaves=0",
                    "solutions_found=0",
                    "large_primes_unproved=0",
                ]

                print_banner("Step 3/5: Rust Certification omega(N) <= 9")
                t0 = time.perf_counter()
                rc, out = run_cmd_stream([str(binary), "--certify-omega", "9"], REPO_ROOT, env)
                dt = time.perf_counter() - t0
                markers_ok = all(m in out for m in required_markers) and "SUMMARY omega <= 9:" in out
                results.append(
                    StepResult(
                        "Rust certify omega <= 9",
                        "PASS" if (rc == 0 and markers_ok) else "FAIL",
                        dt,
                        "verified zero uncertified/solutions/unproved" if markers_ok else f"exit={rc}, marker mismatch",
                    )
                )

                print_banner("Step 4/5: Rust Certification N > 10^57 (omega 10..18)")
                t0 = time.perf_counter()
                rc, out = run_cmd_stream(
                    [str(binary), "--certify-magnitude", "57", "10", "18"], REPO_ROOT, env
                )
                dt = time.perf_counter() - t0
                markers_ok = (
                    all(m in out for m in required_markers)
                    and "SUMMARY magnitude <= 10^57 (omega=10..=18):" in out
                )
                results.append(
                    StepResult(
                        "Rust certify N > 10^57",
                        "PASS" if (rc == 0 and markers_ok) else "FAIL",
                        dt,
                        "verified zero uncertified/solutions/unproved" if markers_ok else f"exit={rc}, marker mismatch",
                    )
                )

        # Step 6: Python Audits
        if args.skip_audit:
            results.append(StepResult("Python arithmetic & paper audits", "SKIP", 0.0))
        else:
            print_banner("Step 5/5: Independent Python Arithmetic & Manuscript Audits")
            t0 = time.perf_counter()
            rc1, _ = run_cmd_stream([sys.executable, str(VERIFY_SCRIPT)], REPO_ROOT, env)
            rc2, _ = run_cmd_stream([sys.executable, str(AUDIT_SCRIPT)], REPO_ROOT, env)
            dt = time.perf_counter() - t0
            ok_audit = rc1 == 0 and rc2 == 0
            results.append(
                StepResult(
                    "Python arithmetic & paper audits",
                    "PASS" if ok_audit else "FAIL",
                    dt,
                    f"verify={rc1}, audit={rc2}",
                )
            )
    except KeyboardInterrupt:
        print("\nInterrupted by user.", file=sys.stderr)
        results.append(StepResult("Execution", "FAIL", 0.0, "KeyboardInterrupt"))

    return _finish(results, args.pause)


def _finish(results: list[StepResult], pause: bool) -> int:
    print_banner("Verification Summary")
    name_w = max((len(r.name) for r in results), default=20)
    print(f"{'Step':<{name_w}}  {'Status':<6}  {'Time':>8}  Details")
    print(f"{'-' * name_w}  {'-' * 6}  {'-' * 8}  {'-' * 30}")
    for r in results:
        print(f"{r.name:<{name_w}}  {r.status:<6}  {r.duration_s:7.2f}s  {r.detail}")

    failed = [r for r in results if r.status == "FAIL"]
    exit_code = 1 if failed or not results else 0
    print(f"\nOverall status: {'PASS' if exit_code == 0 else 'FAIL'}")

    if pause:
        try:
            input("\nPress Enter to exit...")
        except EOFError:
            pass
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
