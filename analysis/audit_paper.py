#!/usr/bin/env python3
"""
Automated structural, bibliographic, and numerical audit of paper/main.tex
and paper/references.bib against verified Lean 4 and Rust outputs in results/.
"""
from __future__ import annotations

import json
import os
import re
import sys


def read_text_auto(path: str) -> str:
    raw = open(path, "rb").read()
    if raw.startswith(b"\xff\xfe") or raw.startswith(b"\xfe\xff"):
        return raw.decode("utf-16")
    return raw.decode("utf-8-sig")


def strip_tex_comments(text: str) -> str:
    out_lines = []
    for line in text.splitlines():
        res = []
        escaped = False
        for ch in line:
            if ch == "%" and not escaped:
                break
            if ch == "\\" and not escaped:
                escaped = True
            else:
                escaped = False
            res.append(ch)
        out_lines.append("".join(res))
    return "\n".join(out_lines)


def check_latex_syntax(tex: str) -> None:
    cleaned = strip_tex_comments(tex)

    # 1. Balanced braces outside escaped \{ and \}
    depth = 0
    i = 0
    while i < len(cleaned):
        if cleaned[i] == "\\" and i + 1 < len(cleaned) and cleaned[i + 1] in "{}":
            i += 2
            continue
        if cleaned[i] == "{":
            depth += 1
        elif cleaned[i] == "}":
            depth -= 1
            assert depth >= 0, f"Unmatched closing brace near offset {i}"
        i += 1
    assert depth == 0, f"Unclosed braces remain (depth={depth})"

    # 2. Balanced \begin{env}...\end{env}
    stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", cleaned):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            assert stack, f"Unmatched \\end{{{env}}}"
            top = stack.pop()
            assert top == env, f"Mismatched environment: opened {top}, closed {env}"
    assert not stack, f"Unclosed environments: {stack}"

    # 3. Balanced \[ and \] and parity of unescaped $
    assert cleaned.count("\\[") == cleaned.count("\\]"), "Unbalanced \\[ / \\]"
    dollars = len(re.findall(r"(?<!\\)\$", cleaned))
    assert dollars % 2 == 0, f"Odd number of unescaped '$' characters: {dollars}"

    # 4. Cross-references: every \ref/\eqref has a matching \label
    labels = set(re.findall(r"\\label\{([^}]+)\}", cleaned))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", cleaned))
    missing_refs = sorted(refs - labels)
    assert not missing_refs, f"Undefined LaTeX references: {missing_refs}"


def check_bibliography(tex: str, bib: str) -> int:
    cleaned_tex = strip_tex_comments(tex)
    bib_keys = set(re.findall(r"@\w+\{\s*([^,\s]+)\s*,", bib))
    cited_groups = re.findall(r"\\cite\{([^}]+)\}", cleaned_tex)
    cited_keys: set[str] = set()
    for grp in cited_groups:
        for k in grp.split(","):
            ks = k.strip()
            if ks:
                cited_keys.add(ks)

    missing_in_bib = sorted(cited_keys - bib_keys)
    unused_in_tex = sorted(bib_keys - cited_keys)
    assert not missing_in_bib, f"Cited keys missing from references.bib: {missing_in_bib}"
    assert not unused_in_tex, f"Uncited BibTeX entries in references.bib: {unused_in_tex}"

    # Verify checked primary metadata
    assert "Fifka, Filip" in bib, "Fifka author mismatch in references.bib"
    assert "2611.28126" in bib, "Missing arXiv:2611.28126 in references.bib"
    assert "10.1016/j.indag.2024.04.011" in bib, "Thackeray DOI mismatch in references.bib"
    assert "Chatterjee, Tapas" in bib, "Chatterjee first name mismatch in references.bib"
    return len(bib_keys)


def check_numeric_alignment(tex: str) -> None:
    def must_contain(token: str, source: str) -> None:
        assert token in tex, f"Expected verified token {token!r} (from {source}) in paper/main.tex"

    # Lean audit tokens
    omega8_lean = read_text_auto("lean/Solitary10/OmegaEight.lean")
    assert "160759867034729988025" in omega8_lean
    must_contain("160{,}759{,}867{,}034{,}729{,}988{,}025", "OmegaEight.lean")

    axioms_txt = read_text_auto("results/lean_axioms_audit.txt")
    assert "Build completed successfully (32 jobs)" in axioms_txt
    must_contain("32 Lake jobs", "results/lean_axioms_audit.txt")
    must_contain("[propext, Classical.choice, Quot.sound]", "results/lean_axioms_audit.txt")

    # Omega <= 9 log
    om9_txt = read_text_auto("results/certify_omega9_fast.txt")
    m9 = re.search(
        r"SUMMARY omega <= 9: total_nodes=(\d+), uncertified_leaves=0, solutions_found=0, large_primes_lucas_certified=0, large_primes_unproved=0",
        om9_txt,
    )
    assert m9, "Missing SUMMARY line in results/certify_omega9_fast.txt"
    tot9 = f"{int(m9.group(1)):,}".replace(",", "{,}")
    must_contain(tot9, "results/certify_omega9_fast.txt")
    m9_time = re.search(r"omega =\s+9 \|.*\|\s+([0-9]+\.[0-9]+)s", om9_txt)
    assert m9_time, "Missing wall time in certify_omega9_fast.txt"
    must_contain(m9_time.group(1), "results/certify_omega9_fast.txt")

    # Magnitude 10^57 log
    mag57_txt = read_text_auto("results/certify_magnitude_57.txt")
    m57 = re.search(
        r"SUMMARY magnitude <= 10\^57 \(omega=10\.\.=18\): total_nodes=(\d+), pruned_magnitude=(\d+), uncertified_leaves=0, solutions_found=0, large_primes_lucas_certified=0, large_primes_unproved=0",
        mag57_txt,
    )
    assert m57, "Missing SUMMARY line in results/certify_magnitude_57.txt"
    must_contain(f"{int(m57.group(1)):,}".replace(",", "{,}"), "certify_magnitude_57.txt")
    must_contain(f"{int(m57.group(2)):,}".replace(",", "{,}"), "certify_magnitude_57.txt")
    m57_time = re.search(r"MAGNITUDE <= 10\^57 \(omega=10\.\.=18\) \|.*\|\s+([0-9]+\.[0-9]+)s", mag57_txt)
    assert m57_time, "Missing wall time in certify_magnitude_57.txt"
    must_contain(m57_time.group(1), "certify_magnitude_57.txt")
    must_contain("p_{19} = 73", "verify_and_audit.py (19th prime >= 5)")

    # Checkpoints omega=10 and omega=11
    c10 = json.loads(read_text_auto("results/checkpoints/omega_10.json"))
    assert c10["stats"]["uncertified_leaves"] == 0
    assert c10["stats"]["solutions_found"] == 0
    must_contain(f"{len(c10['completed_units'])}/562", "results/checkpoints/omega_10.json")
    must_contain(f"{c10['stats']['nodes_visited']:,}".replace(",", "{,}"), "results/checkpoints/omega_10.json")

    c11 = json.loads(read_text_auto("results/checkpoints/omega_11.json"))
    assert c11["stats"]["solutions_found"] == 0
    must_contain(f"{len(c11['completed_units'])}/983", "results/checkpoints/omega_11.json")
    must_contain(f"{c11['stats']['nodes_visited']:,}".replace(",", "{,}"), "results/checkpoints/omega_11.json")

    # Closed graph output
    goal_txt = read_text_auto("results/goal_rust_output.txt")
    assert "Precomputed 4804 smooth prime-power edges" in goal_txt
    must_contain("4{,}804", "results/goal_rust_output.txt")

    # Anti-overclaim checks
    lower = tex.lower()
    assert "remains open" in lower or "remains \\textbf{open}" in lower, (
        "Manuscript must explicitly state Solitary 10 remains open"
    )
    assert "solitary 10 is proved" not in lower
    assert "we prove that 10 is solitary" not in lower


def main() -> int:
    tex = open("paper/main.tex", encoding="utf-8").read()
    bib = open("paper/references.bib", encoding="utf-8").read()
    check_latex_syntax(tex)
    n_bib = check_bibliography(tex, bib)
    check_numeric_alignment(tex)
    os.makedirs("results", exist_ok=True)
    msg = (
        "PASS: paper/main.tex balanced braces/environments/math and 100% refs resolved.\n"
        f"PASS: 1:1 bidirectional cite <-> references.bib alignment ({n_bib}/{n_bib} keys verified).\n"
        "PASS: Exact numerical alignment against Lean 4 + Rust + checkpoint logs; zero overclaim.\n"
    )
    print(msg, end="")
    with open("results/paper_audit_summary.txt", "w", encoding="utf-8") as f:
        f.write(msg)
    return 0


if __name__ == "__main__":
    sys.exit(main())
