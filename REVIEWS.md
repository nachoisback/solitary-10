# Peer-Review Dossier & Adversarial Referee Audit (`Solitary 10`)

Questo documento raccoglie i verdetti integrali dei **3 referee specialistici indipendenti** (invocati in parallelo senza permessi di scrittura) e il registro dettagliato delle azioni correttive e delle ri-verifiche eseguite.

---

## Quadro Sintetico delle Revisioni

| Referee | Ambito Audit | Verdetto Pre-Rimediazione | Esiti Principali | Stato Post-Rimediazione |
|---|---|---|---|---|
| **Lean 4 Formal Verification Auditor** | Tutti i file in [lean/](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10.lean) | **SOUND** | `0 CRITICAL`, `0 MAJOR`, `3 MINOR` (helper ridondanti/non usati), zero `sorry`/assiomi custom | Pulito (`last_ge_of_pairwise` rimosso); `lake build` exit `0` su tutti i 25 teoremi |
| **Analytic Number Theory Referee** | Teoria, `Advanced.lean`, `OmegaSix.lean`, `REPORT.md`, output Rust/Python | **REJECT** *(standard Annals / Math. Comp.)* | Stale draft `REPORT.md` pre-`/goal` (18 vs 25 teoremi, vecchi numeri Rust, `hunter.rs` descritto impropriamente come chiusura ciclotomica, `goal_rust_output.txt` troncato), imprecisioni bibliografiche (`arXiv:2412.02701`, Rossi 2026), overframing mod-4, dimostrazione analitica di densità su $[31/25, \infty)$ | Tutte le imprecisioni corrette in `Advanced.lean`, `graph_solver.rs`, `verify_and_audit.py` e `REPORT.md`; onestà epistemica preservata sullo stato aperto |
| **Computational Soundness Referee** | [bigint.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/bigint.rs), [arith.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/arith.rs), [certifier.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/certifier.rs), [graph_solver.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/graph_solver.rs), [main.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/main.rs) | **UNSOUND** | **1 `[CRITICAL]`** (`lb == 9/5` quando `rem == 0 && !all_fixed()`), **2 `[MAJOR]`** (`d - 1 > u32::MAX` skip silenzioso; overflow `next_prime_ge`), **3 `[MINOR]`** | **Tutti i 6 finding risolti**, test di regressione aggiunti (`7/7` passati), `omega <= 8` rieseguito (`uncert = 0`, `large_primes_unproved = 0`) |

---

## 1. Report 1 — Lean 4 Formal Verification Auditor

- **Verdetto:** **SOUND** (`0 CRITICAL`, `0 MAJOR`, `3 MINOR`, `4 INFO`).
- **Verifica assiomi e definizioni:**
  - Zero `sorry`, `admit`, `axiom` custom, `native_decide`, `unsafe` o scorciatoie di metaprogrammazione.
  - Tutte le definizioni (`divisors`, `sigma`, `IsPrime`, `isPrimeBool`, `IsFriendOf10`, `Solitary10Conjecture`, `minDiv`, `vp`, `factorList`, `listProdPow`, `listProdSigma`, `listProdP`, `listProdSub1`, `listProdExcess`) sono matematicamente fedeli senza casi vacui o fughe ai bordi (`n=0`, `n=1`, `e=0`, sottrazione troncata).
  - Tutti i **25 teoremi** in [Solitary10.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10.lean) sono stati verificati non vacui.
- **Finding `[MINOR]`:**
  1. `last_ge_of_pairwise` in `OmegaSix.lean:967-968` risultava inutilizzato. **Risolto:** rimosso in [OmegaSix.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/OmegaSix.lean).
  2. `prime_thirteen` (`Structural.lean:16`) duplicava `prime_13` (`OmegaSix.lean:610`). **Nota:** entrambi usati localmente nei rispettivi moduli senza cicli di importazione; innocuo.
  3. Parametro `_ha : a > 0` inutilizzato in `sigma_mul_ge` (`Sigma.lean:143`). **Nota:** preservato per stabilità di firma verso `Structural.lean`.

---

## 2. Report 2 — Analytic & Elementary Number Theory Referee

- **Verdetto:** **REJECT** *(a standard Annals of Mathematics / Mathematics of Computation, dato che la congettura principale resta aperta e i risultati locali in Lean sono elementari rispetto allo stato dell'arte computazionale di Fifka Nov 2026; corrisponderebbe a **MAJOR REVISIONS** come artefatto di formalizzazione ITP/CPP una volta riallineato `REPORT.md`)*.
- **Critiche `[CRITICAL]` / `[MAJOR]` / `[MINOR]` rilevate sulla bozza pre-`/goal`:**
  1. **`[CRITICAL]` Disallineamento `REPORT.md` (pre-`/goal`) vs codice corrente:** la bozza di `REPORT.md` riportava ancora 18 teoremi invece di 25, i vecchi output di `rust_certifier_output.txt` invece di [goal_rust_output.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/goal_rust_output.txt), descriveva [hunter.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/hunter.rs) come *"chiusure ciclotomiche parziali"* (mentre `hunter.rs` fa inserimento a 1 passo con `unwrap_or(2)` ignorando `v3, v5`), e ometteva [graph_solver.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/graph_solver.rs). **Risolto:** `REPORT.md` completamente riscritto sui risultati correnti post-rimediazione, distinguendo chiaramente `hunter.rs` (campionamento a 1 passo) da `graph_solver.rs` (chiusura transitiva).
  2. **`[CRITICAL]` Output troncato in `results/goal_rust_output.txt`:** la riga 28 terminava dopo `top closed graphs found:` con lista vuota. **Risolto:** aggiunto messaggio esplicito in [graph_solver.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/graph_solver.rs#L533-L537) e rigenerato [goal_rust_output.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/goal_rust_output.txt).
  3. **`[MAJOR]` Overframing e gap vs SOTA in `Advanced.lean`:** `friend_impossible_all_3mod4_when_a5_odd` è una congruenza elementare mod 4 (`σ(N) ≡ 3 ≢ 1 (mod 4)`), non una grande ostruzione strutturale, e `841,811,325,580,225` è 23+ ordini di grandezza sotto `N > 10^38` (Fifka 2026). **Risolto:** docstring in [Advanced.lean](file:///c:/Users/Danie/Desktop/Progetto%2010/lean/Solitary10/Advanced.lean#L274-L391) e prosa in `REPORT.md` ricalibrate con precisione epistemica.
  4. **`[MINOR]` Errori bibliografici:** `arXiv:2412.02701` è firmato solo da **Sagar Mandal** (non "S. Mandal & S. Mandal"); rimossi dettagli non verificati nei file primari locali su Rossi (2026); chiarita la nota su Mandal `625 * 9^(ω-3)` in [verify_and_audit.py](file:///c:/Users/Danie/Desktop/Progetto%2010/analysis/verify_and_audit.py#L152-L156).
- **Contributo Teorico Chiave del Referee (Dimostrazione dell'Ostruzione alle Chiusure Locali/Archimedee):**
  - Ogni modulo 2-adico $2^k$ ($k \ge 3$) è soddisfatto scegliendo un primo $p \equiv 1 \pmod{2^k}$ ($\sigma(p^{2a}) \equiv 2a+1 \pmod{2^k}$ è suriettivo su $(\mathbb{Z}/2^k\mathbb{Z})^\times$).
  - L'ostruzione su $P_{\max}$ non forza divergenza per la presenza di primi **self-folding** ($\sigma(P^2)/3^{v_3}$ con fattori tutti $< P$), ad esempio: $67^2+67+1 = 3\cdot 7^2\cdot 31$, $79^2+79+1 = 3\cdot 7^2\cdot 43$, $137^2+137+1 = 7\cdot 37\cdot 73$, $149^2+149+1 = 7\cdot 31\cdot 103$, $163^2+163+1 = 3\cdot 7\cdot 19\cdot 67$, $181^2+181+1 = 3\cdot 79\cdot 139$.
  - **Teorema di Densità Locale-Archimedea:** usando primi $p \equiv 47 \pmod{120}$ ($p \equiv 2 \pmod 3$, $p \equiv 2 \pmod 5$, $p \equiv 7 \pmod 8$, quindi $v_3(\sigma(p^2)) = v_5(\sigma(p^2)) = 0$ e $\sigma(p^2) \equiv 1 \pmod 8$), la serie $\sum_{p \equiv 47 \pmod{120}} \log I(p^2) = \infty$ con termini $\to 0$ rende l'insieme degli indici di abbondanza compatibili con *tutte* le leggi locali note **denso in $[31/25, \infty)$**.

---

## 3. Report 3 — Computational Soundness Referee

- **Verdetto Pre-Rimediazione:** **UNSOUND** (`1 CRITICAL`, `2 MAJOR`, `3 MINOR`).
- **Finding e Rimediazioni Implementate:**

| ID | Gravità | File & Righe Originarie | Bug Individuato | Fix Applicato e Verificato |
|---|---|---|---|---|
| **CS-1** | **`CRITICAL`** | `certifier.rs:645-665` | Quando `lb == 9/5`, `rem == 0` e `!st.all_fixed()`, il ramo `else` scartava lo stato incrementando `pruned_lower_bound` invece di fissare i primi `Free` a `min_e` via `apply_fix_prime` — potendo potenzialmente scartare un vero amico di 10! | Fissati ora tutti i primi `Free` a `min_e` tramite `apply_fix_prime` quando `rem == 0 && !all_fixed()`, verificando poi `v3_fixed == 2`, `v5_fixed == v5_target`, `sigma_mod8_fixed == 5` ([certifier.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/certifier.rs#L662-L702)). |
| **CS-2** | **`MAJOR`** | `certifier.rs:1060` | In `solve_all_primes_chosen`, se `d - 1 > u32::MAX` (`try_from` fallito), il candidato veniva saltato silenziosamente senza verificare `sigma_factors_inside_set` né marcare `uncertified_leaves += 1`. | Aggiunto ramo `else if sigma_factors_inside_set(...) { stats.uncertified_leaves += 1; return; }` ([certifier.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/certifier.rs#L1148-L1151)). |
| **CS-3** | **`MAJOR`** | `arith.rs:58-67`, `certifier.rs:793-800` | Possibile wrap/panic `u64` in `next_prime_ge(eff_cursor)` per `eff_cursor` oltre $2^{64}-59$. | Sostituito ovunque con `next_prime_ge_checked` ([arith.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/arith.rs#L58-L71)) e propagazione `Option` sicura in `smallest_unused_primes_typed`, `upper_bound`, `prime_cap_within`, `expand_one_level` e `dfs`. |
| **CS-4** | **`MINOR`** | `arith.rs:268-278`, `certifier.rs` | `LARGE_PRIMES_UNPROVED` era tracciato solo a livello globale (`main.rs`), non dentro `CertStats.uncertified_leaves` per i chiamanti libreria/test. | Tracciato delta `unproved_after - unproved_before` dentro `certify_omega` e sommato a `total.uncertified_leaves` ([certifier.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/certifier.rs#L253-L355)). |
| **CS-5** | **`MINOR`** | `bigint.rs:396-417` | `BigRat::to_approx_f64` collassava a `0.0` o `inf` se i bit-length di numeratore e denominatore differivano di $\ge 53$. | Scalati indipendentemente `shift_n` e `shift_d` con moltiplicazione finale per `2^(shift_n - shift_d)` ([bigint.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/bigint.rs#L396-L410)). |
| **CS-6** | **`MINOR`** | `arith.rs:340-348` | Possibile overflow teorico `t * t` nel fallback di divisione per tentativi in `factor_u128_rec`. | Sostituito con `t.checked_mul(t).map_or(false, |sq| sq <= n)` ([arith.rs](file:///c:/Users/Danie/Desktop/Progetto%2010/rust_certifier/src/arith.rs#L348)). |

---

## 4. Ri-Verifica Finale Post-Rimediazione

Dopo aver applicato **tutte** le correzioni sopra descritte:
1. **`lake build` (`c:\Users\Danie\Desktop\Progetto 10\lean`):** `Command exited with code 0`, **0 errori, 0 warning**, tutti i **25 teoremi** dipendono esclusivamente da `[propext, Classical.choice, Quot.sound]`.
2. **`py analysis/verify_and_audit.py`:** `Command exited with code 0`, tutti gli assert e le identità aritmetiche superate.
3. **`RUSTFLAGS="-D warnings" cargo test --release`:** **7/7 test unitari passati in `0.01s`** con 0 warning (incluso `test_referee_regression_guards` che verifica `CS-3`, `CS-5` e `apply_fix_prime`).
4. **Riesecuzione completa `solitary10.exe --test-sanity --certify-omega 8 --solve-closed-graph`:**
   - `omega <= 8`: `115,822` nodi (`37.604s`), **`uncertified_leaves = 0`**, **`solutions_found = 0`**, `large_primes_lucas_certified = 4`, **`large_primes_unproved = 0`**.
   - `Closed-graph solver`: sanity positiva su `[6, 28, 496]`, `[30]`, `[140, 2480, 6200]`; `4,804` edge smooth precomputati fino a `p <= 250,000`; nessuna chiusura trovata entro il cap `50,000` per $11 \le \omega \le 20$.

---

## 5. Aggiornamento Estensione Paper (Pilastri A, B, C — 27 Novembre 2026)

- **Audit automatici superati dopo tutte le modifiche finali:**
  1. `lake build` (`lean/`): 32 job Lake, 0 errori, 0 warning, 30 `#print axioms` verificati su `[propext, Classical.choice, Quot.sound]` in [lean_axioms_audit.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/lean_axioms_audit.txt) (inclusi `checkCert_sound`, `friend_omega_ge_8`, `friend_ge_omega8_bound`).
  2. `RUSTFLAGS="-D warnings" cargo test --release` (`rust_certifier/`): **`27/27` test unitari passati in `3.31s`**, 0 warning.
  3. Benchmark finali su eseguibile release finale: `omega <= 9` in **`3.763s`** ([certify_omega9_fast.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_omega9_fast.txt), `uncert=0`, `large_primes_unproved=0`) e `magnitude <= 10^57` (`omega = 10..18`) in **`10.556s`** ([certify_magnitude_57.txt](file:///c:/Users/Danie/Desktop/Progetto%2010/results/certify_magnitude_57.txt), `uncert=0`, `large_primes_unproved=0`).
  4. `py analysis/verify_and_audit.py` e `py analysis/audit_paper.py`: entrambi superati (`Command exited with code 0`), verificando tutte le costanti esatte, il bilanciamento LaTeX di [main.tex](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/main.tex), la corrispondenza 1:1 delle 13 voci di [references.bib](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/references.bib) e l'assenza di overclaim.
- **Nota sul Pilastro D (secondo round subagent):** i 3 referee specialistici per la revisione sul manoscritto finale (`Formal Verification`, `Computational Soundness`, `Analytic Number Theory`) sono stati fermati su richiesta esplicita dell'utente prima della consegna dei rispettivi verdetti sul paper esteso; una eventuale rilettura formale di [main.tex](file:///c:/Users/Danie/Desktop/Progetto%2010/paper/main.tex) e delle ultime ottimizzazioni Rust (`Mont64`, `Rem2WindowFilter`, guardia pre-fattorizzazione) prima dell'invio ad arXiv è pertanto raccomandata.
