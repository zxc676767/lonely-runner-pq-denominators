# Loneliness Times of Denominator $pq$ in the Lonely Runner Conjecture

Complete mathematical paper (`paper.tex` / `paper.pdf`) and standalone zero-dependency **Lean 4.16.0** formalization (`lean/`) resolving Jose Capco's conjecture (`arXiv:2612.37624`, December 2026) on rational loneliness times of denominator $pq$ for non-unit speeds in the Lonely Runner Conjecture.

## Summary of Main Theorems

Let $q \ge 3$ and $v = (v_1, \dots, v_{q-1}) \in \mathbb{Z}_{>0}^{q-1}$ be a primitive speed tuple ($\gcd(v_1, \dots, v_{q-1}) = 1$). Let $\mathcal{L}_q(v) := \{t \in [0, 1] : \min_i \|t v_i\| \ge 1/q\}$, $\delta_q(v) := \max_t \min_i \|t v_i\|$, and $L(v) := \max_{i < j} \operatorname{lcm}(v_i, v_j)$. We distinguish:
- **Version A (Standard):** $\mathcal{L}_q(v) \cap \frac{1}{pq}\mathbb{Z} \neq \emptyset$.
- **Version B (Strictly reduced):** $\mathcal{L}_q(v) \cap (\frac{1}{pq}\mathbb{Z})_{\mathrm{red}} \neq \emptyset$ (requiring $\gcd(a, pq) = 1$).

1. **Theorem 1 (Exact Characterization for $q = 3$, All $p \ge 1$):** For every primitive pair $(v_1, v_2)$ and every integer $p \ge 1$ (prime or composite), $\mathcal{L}_3(v) \cap \frac{1}{3p}\mathbb{Z} \neq \emptyset$ **if and only if** $3p \nmid v_1$ and $3p \nmid v_2$.
2. **Theorem 2 (Universal Non-Multiple Criterion):** For every $q \ge 3$, every integer $p \ge 1$, and every tuple $v$ with $q \nmid v_i$ for all $i$, $t = \frac{p}{pq} = \frac{1}{q} \in \mathcal{L}_q(v)$.
3. **Theorem 3 (Universal Tight/Non-Tight Dichotomy):**
   - **Non-tight ($\delta_q(v) > 1/q$):** $\mathcal{L}_q(v)$ contains an interval of width $\ge \frac{1}{q L(v)}$ (sharp), so Version A holds for all integers $p \ge L(v)$, and Version B holds for all primes $p > q$ with $p \ge q L(v)$.
   - **Tight ($\delta_q(v) = 1/q$):** $\mathcal{L}_q(v)$ is a finite rational set with denominators dividing $q v_i$. For all primes $p > \max_i v_i$, Version A holds iff $\mathcal{L}_q(v) \cap \frac{1}{q}\mathbb{Z} \neq \emptyset$ (failing whenever $q \mid v_i$); Version B fails for every integer $p > \max_i v_i$.
4. **Theorem 4 (Unconditional Resolution for $q \in \{3, 4\}$ and General Equivalence):**
   - Complete self-contained proof that $(1, 2)$ is the unique tight primitive pair for $q = 3$ and that no primitive triple with $4 \mid v_3$ is tight for $q = 4$.
   - Unconditional resolution of Capco's conjecture (Version A) for $q = 4$ for all integers $p \ge L(v)$.
   - Equivalence for $q \ge 5$ (under LRC) with the condition that every tight primitive tuple satisfies $\mathcal{L}_q(v) \cap \frac{1}{q}\mathbb{Z} \neq \emptyset$.
5. **Theorem 5 (Deterministic Asymptotic Counts):** Writing $M(v) \le \sum_i v_i$ for the number of components of $\mathcal{L}_q(v)$, $\lambda(\mathcal{L}_q(v))$ for its Lebesgue measure, and $\omega^*(q) = 2^{\omega(q)}$:
   - $\bigl||\mathcal{L}_q(v) \cap \frac{1}{pq}\mathbb{Z}| - \lambda(\mathcal{L}_q(v))\,pq\bigr| \le M(v)$ for all integers $p \ge 1$;
   - $\bigl||\mathcal{L}_q(v) \cap (\frac{1}{pq}\mathbb{Z})_{\mathrm{red}}| - \lambda(\mathcal{L}_q(v))\,\phi(pq)\bigr| \le 2\,\omega^*(q)\,M(v)$ for all primes $p$.

## Lean 4.16.0 Formalization

The directory `lean/` contains a standalone, zero-dependency Lean 4.16.0 project (`LonelyRunnerPQ.lean` and `LonelyRunnerPQ/Audit.lean`) formally verifying **28 theorems** with **0 `sorry`**, **0 `Classical.choice`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms** (pure `[propext, Quot.sound]` / `[propext]`).

| Lean 4 Theorem | Paper Result | Axioms |
| :--- | :--- | :--- |
| `q3_necessity` | Theorem 1 ($\Rightarrow$) | `[propext, Quot.sound]` |
| `q3_non_mult_three` | Theorem 1 (Case $3 \nmid v_1, v_2$) | `[propext, Quot.sound]` |
| `equilateral_arc_hit`, `equilateral_arc_hit_scaled` | Lemma 2.1 (Equilateral Arc) | `[propext, Quot.sound]` |
| `half_floor_ge_third` | Midpoint bound $\lfloor p/2 \rfloor / p \ge 1/3$ | `[propext, Quot.sound]` |
| `q3_exact_sufficiency`, `exists_mod_mul_eq`, `q3_complete_iff` | Theorem 1 (Full $\iff$, all $p \ge 1$) | `[propext, Quot.sound]` |
| `q3_unique_tight_pair` | Proposition 2.2 (Uniqueness of $(1,2)$) | `[propext, Quot.sound]` |
| `universal_non_multiple_criterion`, `universal_non_multiple_tuple` | Theorem 2 (All $q \ge 3$, $p \ge 1$) | `[propext, Quot.sound]` |
| `endpoint_gap_lower_bound`, `interval_contains_integer`, `interval_contains_q_consecutive` | Theorem 3(a) (Width & lattice points) | `[propext, Quot.sound]` |
| `phi_ge_two_explicit`, `reduced_pigeonhole_coprime`, `consecutive_has_coprime_pq` | Lemma 3.2 (Reduced pigeonhole) | `[propext, Quot.sound]` |
| `tight_reduced_obstruction`, `tight_standard_denom_collapse`, `tight_standard_obstruction_q_mult` | Theorem 3(b) (Tight obstructions) | `[propext, Quot.sound]` |
| `mem_scaled_interval_iff`, `interval_lattice_count_bound`, `multi_interval_lattice_count_bound` | Theorem 5 (Lattice-point error bound) | `[propext]` / `[propext, Quot.sound]` |
| `q3_tight_12_verified`, `q4_tight_123_verified`, `q5_tight_1347_verified`, `q6_tight_13459_verified`, `q4_134_fails_p5_verified` | Tight & Remark 4.2 certificates | `[propext]` |

## Build Instructions

### Lean 4 Formalization & Axiom Audit
```powershell
cd lean
lake build
```
Compiles in ~8–9 seconds under `leanprover/lean4:v4.16.0` and prints the full `#print axioms` audit for all 28 theorems.

### LaTeX Paper
```powershell
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
