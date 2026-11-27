# Solitary 10 Conjecture — Formalizzazione Lean 4, Certificazione Rust ($N > 10^{57}$) e Manoscritto (Novembre 2026)

## Verdetto Scientifico ed Epistemico (Aggiornato al 27 Novembre 2026)

La congettura **"10 è un numero solitario"** — ovvero:
$$\forall N \in \mathbb{N}_{>0},\quad N \neq 10 \implies 5\,\sigma(N) \neq 9\,N$$
resta **un problema aperto** (*open problem*). Tutti i risultati raggiunti da questo progetto sono sintetizzati qui sotto senza alcuna sovrastima:

| Affermazione / Risultato | Stato Epistemico | Evidenza Verificata |
|---|---|---|
| Teoremi strutturali + checker deterministico di certificati `checkCert_sound` + $\boldsymbol{\omega(N) \ge 8}$ e $\boldsymbol{N \ge 160{,}759{,}867{,}034{,}729{,}988{,}025 \approx 1.608 \times 10^{20}}$ | **PROVED IN LEAN 4 (PILLAR A)** | 30 `#print axioms` in [Solitary10.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10.lean) + [Certificate.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/Certificate.lean) + [CertOmega6.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/CertOmega6.lean) + sharded `CertOmega7*` + [OmegaEight.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/OmegaEight.lean); 32 job Lake, 0 errori, 0 warning, solo `[propext, Classical.choice, Quot.sound]` ([lean_axioms_audit.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/lean_axioms_audit.txt)) |
| Riproduzione indipendente $\boldsymbol{\omega(N) \ge 10}$ ($\omega \le 9$ escluso) su 12 core | **CERTIFIED BY RUST (0 UNCERTIFIED)** | [certify_omega9_fast.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_omega9_fast.txt): `579,702` nodi totali in **`3.763s`** (`uncert = 0`, `sol = 0`, `large_primes_unproved = 0`; ~24.000x speedup wall-clock vs ~25h CPU di Thackeray) |
| Nuovo record incondizionato di magnitudine $\boldsymbol{N > 10^{57}}$ (supera $N > 10^{38}$ di Fifka di 19 ordini di grandezza) | **CERTIFIED BY RUST + ANALYTIC TAIL (PILLAR B)** | $\omega \le 9$ (`3.763s`) + `--certify-magnitude 57 10 18` ([certify_magnitude_57.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_magnitude_57.txt): `4,087,746` nodi, `176,731` prunes in **`10.556s`**, `uncert = 0`, `sol = 0`, `large_primes_unproved = 0`) + tail analitico $\omega \ge 19 \implies N \ge 11^2 \prod_{i=1}^{19} p_i^2 \approx 5.576 \times 10^{57} > 10^{57}$ (`14.319s` totali) |
| Sonda checkpointed $\omega = 10$ ($\omega \ge 11$) e fattibilità $\omega = 11$ ($\omega \ge 12$) | **PARTIAL CHECKPOINT / FEASIBILITY ONLY** | $\omega = 10$ ([certify_omega10_status.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_omega10_status.txt)): `386/562` unità (`68.7%`, `7,361,317` nodi, `uncert = 0`, ostruzione polo egizio in Unit 0); $\omega = 11$ ([certify_omega11.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_omega11.txt)): `23/983` (`2.3%`, `3,027,955` nodi, `uncert = 4` nel preambolo `mag = None` per $e_5 \ge 56$). Entrambi con `--resume` verificato |
| Nessun amico di 10 ha $\omega(N) \le 10$ ($\implies \omega(N) \ge 11$, $N > 10^{38}$) | **LITERATURE (NOV 2026)** | Filip Fifka, *Every Friend of 10 Has at Least Eleven Distinct Prime Factors*, `arXiv:2611.28126` (novembre 2026, PARI/GP) |
| Manoscritto scientifico e bibliografia verificata (Target: *Math. Comp.* / CPP / JAR / arXiv) | **WRITTEN & AUDITED (PILLAR C)** | [main.tex](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/main.tex) + [references.bib](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/references.bib) (`13/13` citazioni 1:1 verificate da [audit_paper.py](file:///c:/Users/Danie/Desktop/Progetto%2010/analysis/audit_paper.py)) |
| Solitarieta' globale $\forall N \neq 10,\; 5\sigma(N) \neq 9N$ | **OPEN CONJECTURE** | Nessuna prova globale nota; leggi locali + archimedee non bastano (densità in $[31/25, \infty)$) |

---

## 1. Stato dell'Arte al Novembre 2026 (Audit Bibliografico)

1. **Jeffrey Ward (2008, `arXiv:0806.1001`):** ogni amico di $10$ è un quadrato dispari con $5 \mid N$, $3 \nmid N$, almeno un primo $p \equiv 1 \pmod 3$ con $v_p(N) \equiv 2 \pmod 6$, e $\omega(N) \ge 6$.
2. **Henry (Maya) Robert Thackeray (2024, `arXiv:2310.15900`, *Indagationes Mathematicae* 35(3), pp. 595–607, DOI `10.1016/j.indag.2024.04.011`):** prima dimostrazione computazionale esaustiva che $\omega(N) \ge 10$ (~25 ore CPU).
3. **Tapas Chatterjee, Sagar Mandal & Sourav Mandal (2024, `arXiv:2404.00624`):** *A Note on Necessary Conditions for a Friend of 10* — $\omega(N) \ge 7$, esistenza di $r \equiv 1 \pmod{10}$ con $v_r(N) \equiv 4 \pmod{10}$ ($r^4 \mid N$), e $m$ non squarefree in $N = 5^{2a} m^2$.
4. **Sourav Mandal & Sagar Mandal (2024–2026, `arXiv:2404.05771` in *Resonance* 2025; `arXiv:2412.02701` single-authored in *Annals of Oradea Univ.* 2026; `arXiv:2504.08295` in *News Bull. Calcutta Math. Soc.* 2025):** upper bound sui divisori primi minimi $q_2, q_3, q_4, \dots$, identità modulo $8$ su $\sigma(5^{2a}) + \sigma(Q^2)$, e lower bound $625 \cdot 9^{\omega - 3}$ (più debole del prodotto di quadrati di Ward per $\omega \ge 6$).
5. **Caio Rossi (`caioross/solitary10`, 2026) & Filip Fifka (Novembre 2026, `arXiv:2611.28126`):** Rossi ha meccanizzato la chiusura ciclotomica su `solitary10`; Fifka (*"Every Friend of 10 Has at Least Eleven Distinct Prime Factors"*) ha escluso $\omega(N) = 10$ in PARI/GP provando $\omega(N) \ge 11$ e $N > 10^{38}$.
6. **Google DeepMind `formal-conjectures`:** formalizzazione della congettura aperta `is_ten_solitary` in Lean 4.

---

## 2. Pilastro A — Formalizzazione Lean 4 & Certificati Kernel-Checked ($\omega \ge 8$)

Il progetto standalone Lean `v4.36.0` (zero dipendenze esterne, Lake `5.0.0`, [lakefile.toml](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/lakefile.toml)) compila 32 job con **0 errori e 0 warning**, verificando 30 `#print axioms` in [lean_axioms_audit.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/lean_axioms_audit.txt) esclusivamente su `[propext, Classical.choice, Quot.sound]`:

- **[Sigma.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/Sigma.lean) (564 righe, 24 teoremi):** moltiplicatività di $\sigma$, $\sigma(n)$ dispari $\implies n = m^2$, tetto $(p-1)\sigma(p^k) < p^{k+1}$.
- **[Structural.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/Structural.lean) (174 righe, 19 teoremi):** $N$ quadrato dispari, $25 \mid N$, $3 \nmid N$ (via $2025$ e $38025$), $p_{\min}(N) = 5$, $9 \mid \sigma(N)$.
- **[OmegaSix.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/OmegaSix.lean) (1,369 righe, 49 teoremi):** ordine Zero-Zsigmondy su $5^{2a}$, $\omega(N) \ge 6$ (`friend_omega_ge_6`), $v_3(\sigma(N)) = 2$, $\sigma(N) \equiv 5 \pmod 8$, esistenza di $r \equiv 1 \pmod{10}$ con $r^4 \mid N$.
- **[Advanced.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/Advanced.lean) (551 righe, 16 teoremi):** legge $\sigma(p^{2a}) \equiv 1 + a(p+1) \pmod 8$ e modulo $4$; ostruzione per famiglie infinite (`friend_impossible_all_3mod4_when_a5_odd`); smoothness di $\sigma(P_{\max}^v)$; bound $N \ge 841{,}811{,}325{,}580{,}225$.
- **[Certificate.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/Certificate.lean) (4,976 righe, 115 teoremi):** checker deterministico `checkCert` con 17 costruttori `CertTree`, certificati di primalità `PrattCert` (senza `native_decide`), `sigmaPowFast`, bound Fermat-Zsigmondy su $v_5(N) - 1 \le c_5(c_5 - 1)$, e dimostrazione di soundness `checkCert_sound`.
- **[CertOmega6.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/CertOmega6.lean) (`5,691` B, 10 teoremi, 89 nodi `CertTree`) & sharded `CertOmega7*.lean` (`167,492` B, 15 teoremi, 1,155 nodi `CertTree`) + [OmegaEight.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/OmegaEight.lean):** provano formalmente nel kernel `friend_omega_ne_6`, `friend_omega_ne_7`, `friend_omega_ge_8` ($\omega(N) \ge 8$) e `friend_ge_omega8_bound` ($N \ge 160{,}759{,}867{,}034{,}729{,}988{,}025 \approx 1.608 \times 10^{20}$).

---

## 3. Pilastro B — Certificatore Rust Multi-Core, Record $N > 10^{57}$ e Grafi Chiusi

Il crate zero-dipendenze in [rust_certifier/](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/Cargo.toml) compila con `RUSTFLAGS="-D warnings"` a **0 warning** e supera **`27/27` test unitari in `3.31s`** (`cargo test --release`).

- **Motore e Primalità Deterministica ([arith.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/arith.rs), [bigint.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/bigint.rs), [certifier.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/certifier.rs)):** `Mont64` + 7 basi deterministiche di Sinclair per tutti i `u64`, 12 basi Sorenson–Webster fino a $3.317 \times 10^{24}$, certificato deterministico di Lucas/Pratt oltre tale soglia (`large_primes_unproved = 0`), contabilità ciclotomica $\bmod\,5/25/125$, split binario `forbid_v5`/`forced_v5`, `Rem2WindowFilter` per coppie $\Phi_5$-smooth, splitting prefisso `[eff_cursor..eff_case_a)` sui poli, work-stealing `WorkPool` su 12 thread con checkpoint atomici JSON, e guardia pre-fattorizzazione su `exceeds_magnitude_bound` in `apply_fix_prime`.
- **Certificazione incondizionata $\omega \le 9$ ([certify_omega9_fast.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_omega9_fast.txt)):**
  - $\omega = 1\dots 5$: `0` nodi (`0.000s`); $\omega = 6$: `13` nodi (`0.001s`); $\omega = 7$: `250` nodi (`0.002s`); $\omega = 8$: `6,553` nodi (`0.015s`); $\omega = 9$: `572,886` nodi (`3.763s`).
  - Totale: **`579,702` nodi in `3.763s`**, `uncertified_leaves = 0`, `solutions_found = 0`, `large_primes_unproved = 0`.
- **Escalation Record di Magnitudine ([certify_magnitude_43.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_magnitude_43.txt) $\to$ [certify_magnitude_57.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_magnitude_57.txt)):**
  - $N > 10^{43}$ ($\omega = 10\dots 14$): `0.481s` (`232,126` nodi, `uncert = 0`)
  - $N > 10^{46}$ ($\omega = 10\dots 15$): `0.896s` (`461,176` nodi, `uncert = 0`)
  - $N > 10^{50}$ ($\omega = 10\dots 16$): `2.389s` (`1,087,257` nodi, `uncert = 0`)
  - $N > 10^{54}$ ($\omega = 10\dots 17$): `5.565s` (`2,388,895` nodi, `uncert = 0`)
  - **$N > 10^{57}$ ($\omega = 10\dots 18$):** **`10.556s`** (`4,087,746` nodi, `176,731` prune di magnitudine, **`uncert = 0`**, **`sol = 0`**, **`large_primes_unproved = 0`**).
  - Unendo $\omega \le 9$ (`3.763s`), `--certify-magnitude 57 10 18` (`10.556s`) e la coda analitica $\omega \ge 19 \implies N \ge 11^2 \prod_{i=1}^{19} p_i^2 = 5{,}575{,}770{\dots} > 10^{57}$, ogni eventuale amico di $10$ soddisfa incondizionatamente **$N > 10^{57}$** (certificato in `14.319s`).
- **Stato onesto su $\omega = 10$ e $\omega = 11$:**
  - $\omega = 10$ ([omega_10.json](file:///c:/Users/Danie/Desktop/Progetto%2010/results/checkpoints/omega_10.json)): `386/562` unità (`68.7%`), `7,361,317` nodi, `uncert = 0`; l'unità 0 (`{5:2, 7, 11, 13, 31, 97, 52453}`) forma un quasi-polo egizio a $7.78 \times 10^{-8}$ da $9/5$ con `eff = 23,119,622`, `cap = 69,358,841`.
  - $\omega = 11$ ([omega_11.json](file:///c:/Users/Danie/Desktop/Progetto%2010/results/checkpoints/omega_11.json)): `23/983` unità (`2.3%`), `3,027,955` nodi, `sol = 0`, `uncert = 4` nel preambolo `mag = None` per cofattori `(5^{e5+1}-1)/4 > 2^{128}`.
- **Ricerca Controesempi ([goal_rust_output.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/goal_rust_output.txt)):** sanity positiva (`[6, 28, 496]`, `[30]`, `[140, 2480, 6200]`) e `4,804` archi smooth su $p \le 250{,}000$ ($11 \le \omega \le 20$, cap `50,000`), nessun grafo chiuso con $I(N) = 9/5$.

---

## 4. Pilastro C — Manoscritto LaTeX e Audit Automatici

- **[main.tex](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/main.tex)** e **[references.bib](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/references.bib)**: paper completo in inglese con Abstract, Introduction & Nov 2026 Literature Audit, Structural Lean 4 Theorems, Kernel-Checked Certificates ($\omega \ge 8$), Multi-Core Rust Certification & $N > 10^{57}$ Record, Closed-Graph Search, Reproducibility, Limitations & Theoretical Obstructions. (Nessun compilatore `pdflatex`/`latexmk`/`tectonic` installato su questa macchina; sintassi e riferimenti verificati staticamente.)
- **[verify_and_audit.py](file:///c:/Users/Danie/Desktop/Progetto%2010/analysis/verify_and_audit.py)** e **[audit_paper.py](file:///c:/Users/Danie/Desktop/Progetto%2010/analysis/audit_paper.py)**: entrambi superati con exit code `0`, confermando bilanciamento LaTeX, integrità bidirezionale 1:1 di tutte le `13/13` voci BibTeX, allineamento esatto con i log in `results/`, e zero overclaim sullo stato aperto della congettura.
