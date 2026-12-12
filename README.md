# JSP-000884 / Erdős Problem #1064 — Complete Lean 4 Formalization

A complete, zero-`sorry`, zero-warning Lean 4 (`v4.35.0-rc2` + Mathlib `v4.35.0-rc2`) formalization of **Erdős Problem #1064 (`JSP-000884`)**, originally proved mathematically by Florian Luca and Carl Pomerance (*On some problems of Mąkowski–Schinzel and Erdős concerning the arithmetical functions $\phi$ and $\sigma$*, Colloq. Math. 92 (2002), 111–130).

- **Lean formalization author:** Ryan Bethencourt (`@rbethencourt`), developed with **Open Recursion Lean (Gen 7)** AI assistance under human direction and multi-kernel verification.
- **Mathematical solvers:** Florian Luca and Carl Pomerance (2002) *(no mathematical solver claim is made by the formalization author)*.

## Target Theorem (`Erdos1064.erdos_1064`)

Matching `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1064.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`:

```lean
theorem erdos_1064 : HasDensity {n : ℕ | n.totient > (n - n.totient).totient} 1
```

## Proof Architecture (4-Leaf Elementary Gen 7 Decomposition)

1. **Deterministic `(1 - δ)(1 + δ) = 1 - δ² < 1` Criterion (`totient_sub_totient_lt_of_bounds`):** If `φ(n) > δ n`, every prime `p ≤ B` divides `φ(n)`, and `∏_{p | n, p > B} p/(p-1) < 1 + δ`, then `gcd(n, φ(n)) | (n - φ(n))` forces `φ(n - φ(n)) < (1 - δ²) φ(n) < φ(n)`.
2. **Elementary Markov Bounds (`sum_prod_one_add_over_Icc`):** Using `Finset.prod_one_add` and telescoping `∑_{k > B} 1/(k(k-1)) ≤ 1/B`, bounds `#{n ≤ N : φ(n) ≤ δ n} ≤ 3 δ N` and `#{n ≤ N : P_{>B}(n) ≥ 1 + δ} ≤ (2 / (B δ)) N`.
3. **Divergence of `∑_{q ≡ 1 (mod p)} 1/q` (`not_summable_one_div_primes_modEq_one`):** Derived directly from Mathlib's `ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound` using the elementary bound `(x-1) log q ≤ q^(x-1)`.
4. **Block Coprime Counting (`card_coprime_range_le`):** For each prime `p ≤ B`, picks a finite set `Q_p` of primes `q ≡ 1 (mod p)` with large reciprocal sum so `∏_{q ∈ Q_p} (1 - 1/q) ≤ exp(-∑ 1/q) ≤ ε / (4(B+1))`, proving `#{n < N : ¬ p | φ(n)} / N` is arbitrarily small.

## Reproduction & Verification

```bash
lake build
lake env lean --stdin <<'EOF'
import Erdos1064
#print axioms Erdos1064.erdos_1064
EOF
# Expected: 'Erdos1064.erdos_1064' depends on axioms: [propext, Classical.choice, Quot.sound]

lake comparator --inadvisably-no-sandbox --paranoid
```
