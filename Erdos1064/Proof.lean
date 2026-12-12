module

public import Erdos1064.Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section


/-!
# Complete Elementary Lean 4 Proof of JSP-000884 / Erdős Problem #1064 (Luca–Pomerance 2002)

Proves `{n : ℕ | φ n > φ (n - φ n)}.HasDensity 1` via 4 modular Gen 7 leaves:
1. `totient_sub_totient_lt_of_bounds`: `(1 - δ) * (1 + δ) = 1 - δ^2 < 1` criterion.
2. `sum_prime_tail_prod_le`: Markov bound on `n / φ n` and tail Euler product `P_{>B}(n) - 1`.
3. `not_summable_one_div_primes_modEq_one`: `∑_{q ≡ 1 (mod p)} 1/q = ∞` from Mathlib's `PrimesInAP`.
4. `card_not_dvd_totient_le`: Block-residue bound for `{n < N : ¬ p ∣ φ n}`.
-/

open Filter Finset Nat
open scoped Topology

namespace Erdos1064

/-! ### Helper: Real Finset Product Inequalities (avoiding `MulLeftMono ℝ`) -/

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_of_subset_one_le {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [h1 i (hst hi)]
  have hsd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_of_one_le _ _ fun i hi => h1 i (Finset.sdiff_subset hi)
  nlinarith

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hag := hfg a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have htg : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i := ih
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag htg ht0 (le_trans ha0 hag)

/-! ### Helper: Real Euler product formula for `Nat.totient` -/

private lemma totient_cast_eq_mul_prod (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hq := Nat.totient_eq_mul_prod_factors n
  have hr : ((n.totient : ℚ) : ℝ) =
      (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using hr

/-! ### Leaf 1: The `(1 - δ)(1 + δ) = 1 - δ² < 1` Deterministic Criterion -/

private lemma totient_sub_totient_lt_of_bounds {n B : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hδ0 : 0 < δ)
    (h1 : δ * (n : ℝ) < (n.totient : ℝ))
    (h2 : ∀ p, p.Prime → p ≤ B → p ∣ n.totient)
    (h3 : ∏ p ∈ n.primeFactors.filter (fun p => B < p), ((p : ℝ) / ((p : ℝ) - 1)) < 1 + δ) :
    (n - n.totient).totient < n.totient := by
  have hn0 : n ≠ 0 := by omega
  have hφ_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hφ_lt : n.totient < n := Nat.totient_lt n (by omega)
  have hsub_pos : 0 < n - n.totient := by omega
  set g := Nat.gcd n n.totient
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n n.totient
  have hg_dvd_φ : g ∣ n.totient := Nat.gcd_dvd_right n n.totient
  have hg_dvd_sub : g ∣ n - n.totient := Nat.dvd_sub hg_dvd_n hg_dvd_φ
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  -- Prime-factor inclusions: g.pf ⊆ (n - φ n).pf and g.pf ⊆ n.pf
  have hpf_sub : g.primeFactors ⊆ (n - n.totient).primeFactors :=
    Nat.primeFactors_mono hg_dvd_sub (by omega)
  have hpf_n : g.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono hg_dvd_n hn0
  -- Compare Euler products: ∏_{(n-φ n).pf} (1 - 1/p) ≤ ∏_{g.pf} (1 - 1/p)
  have hprod_sub_le :
      ∏ p ∈ (n - n.totient).primeFactors, (1 - (p : ℝ)⁻¹) ≤
        ∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hsplit := Finset.prod_sdiff hpf_sub (f := fun p : ℕ => (1 : ℝ) - (p : ℝ)⁻¹)
    rw [← hsplit]
    have hle1 : ∏ p ∈ (n - n.totient).primeFactors \ g.primeFactors, (1 - (p : ℝ)⁻¹) ≤ 1 := by
      apply prod_le_one_of_nonneg
      · intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      · intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
        linarith
    have hnonneg : 0 ≤ ∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    nlinarith
  -- Split n.pf = g.pf ∪ (n.pf \ g.pf)
  have hsplit_n := Finset.prod_sdiff hpf_n (f := fun p : ℕ => (1 : ℝ) - (p : ℝ)⁻¹)
  -- Every p ∈ n.pf \ g.pf has B < p
  have hdiff_sub : n.primeFactors \ g.primeFactors ⊆ n.primeFactors.filter (fun p => B < p) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rw [Finset.mem_filter]
    refine ⟨hp.1, ?_⟩
    by_contra hle
    push Not at hle
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp.1
    have hp_dvd_φ : p ∣ n.totient := h2 p hp_prime hle
    have hp_dvd_g : p ∣ g := Nat.dvd_gcd hp_dvd_n hp_dvd_φ
    exact hp.2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_g, by omega⟩)
  -- Bound inverse product on n.pf \ g.pf
  have hinv_le :
      ∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ n.primeFactors.filter (fun p => B < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_le_prod_of_subset_one_le hdiff_sub
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    rw [one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    linarith
  have hinv_lt : ∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 1 + δ :=
    lt_of_le_of_lt hinv_le h3
  -- Notice (1 - p⁻¹) * (p / (p - 1)) = 1 for every prime p
  have hcancel :
      (∏ p ∈ n.primeFactors \ g.primeFactors, (1 - (p : ℝ)⁻¹)) *
        (∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  -- Put everything together in ℝ!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hφ_cast : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
    totient_cast_eq_mul_prod n
  have hsub_cast : ((n - n.totient).totient : ℝ) =
      ((n - n.totient : ℕ) : ℝ) * ∏ p ∈ (n - n.totient).primeFactors, (1 - (p : ℝ)⁻¹) :=
    totient_cast_eq_mul_prod (n - n.totient)
  have hsub_nat : ((n - n.totient : ℕ) : ℝ) = (n : ℝ) - (n.totient : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hφ_lt)]
  have hprod_g_eq :
      ∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹) =
        (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) := by
    rw [← hsplit_n]
    calc
      ∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹)
          = (∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹)) * 1 := by ring
      _ = (∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹)) *
            ((∏ p ∈ n.primeFactors \ g.primeFactors, (1 - (p : ℝ)⁻¹)) *
              (∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))) := by
          rw [hcancel]
      _ = ((∏ p ∈ n.primeFactors \ g.primeFactors, (1 - (p : ℝ)⁻¹)) *
            ∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹)) *
            ∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by ring
  have hprod_n_pos : 0 < ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hprod_sub_lt :
      ∏ p ∈ (n - n.totient).primeFactors, (1 - (p : ℝ)⁻¹) <
        (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) * (1 + δ) := by
    calc
      ∏ p ∈ (n - n.totient).primeFactors, (1 - (p : ℝ)⁻¹)
          ≤ ∏ p ∈ g.primeFactors, (1 - (p : ℝ)⁻¹) := hprod_sub_le
      _ = (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) *
            (∏ p ∈ n.primeFactors \ g.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) := hprod_g_eq
      _ < (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) * (1 + δ) :=
            mul_lt_mul_of_pos_left hinv_lt hprod_n_pos
  have hsub_pos_r : (0 : ℝ) < (n : ℝ) - (n.totient : ℝ) := by
    have : (n.totient : ℝ) < (n : ℝ) := by exact_mod_cast hφ_lt
    linarith
  have hsub_lt_real : ((n - n.totient).totient : ℝ) < (n.totient : ℝ) := by
    rw [hsub_cast, hsub_nat]
    calc
      ((n : ℝ) - (n.totient : ℝ)) * ∏ p ∈ (n - n.totient).primeFactors, (1 - (p : ℝ)⁻¹)
          < ((n : ℝ) - (n.totient : ℝ)) * ((∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) * (1 + δ)) :=
            mul_lt_mul_of_pos_left hprod_sub_lt hsub_pos_r
      _ = ((n : ℝ) - (n.totient : ℝ)) * (1 + δ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
      _ < ((1 - δ) * (n : ℝ)) * (1 + δ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) := by
            have h1pd : 0 < 1 + δ := by linarith
            have hdiff : (n : ℝ) - (n.totient : ℝ) < (1 - δ) * (n : ℝ) := by linarith
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdiff h1pd) hprod_n_pos
      _ = (1 - δ ^ 2) * ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
      _ = (1 - δ ^ 2) * (n.totient : ℝ) := by rw [← hφ_cast]
      _ < 1 * (n.totient : ℝ) := by
            have hφ_pos_r : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast hφ_pos
            have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
            nlinarith
      _ = (n.totient : ℝ) := one_mul _
  exact_mod_cast hsub_lt_real

/-! ### Leaf 2: Elementary Markov Bounds on `n / φ n` and Tail Euler Product -/

private lemma card_multiples_Icc_le (N D : ℕ) (hD : 0 < D) :
    ((Finset.Icc 1 N).filter (fun n => D ∣ n)).card ≤ N / D := by
  have hsub : (Finset.Icc 1 N).filter (fun n => D ∣ n) ⊆
      (Finset.Icc 1 (N / D)).image (fun k => D * k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this; omega
    · exact (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hn.1.2)
  calc
    ((Finset.Icc 1 N).filter (fun n => D ∣ n)).card
        ≤ ((Finset.Icc 1 (N / D)).image (fun k => D * k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / D)).card := Finset.card_image_le
    _ = N / D := by simp

private lemma prod_dvd_of_forall_prime_dvd {S : Finset ℕ} (hP : ∀ p ∈ S, p.Prime) {n : ℕ}
    (hdvd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p T)
    have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hT_dvd : (∏ q ∈ T, q) ∣ n := ih hT_prime (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hp_dvd : p ∣ n := hdvd p (Finset.mem_insert_self p T)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hT_prime q hq
      have hne : p ≠ q := fun heq => hpT (heq ▸ hq)
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdiv =>
        hne ((hq_prime.eq_one_or_self_of_dvd p hdiv).resolve_left hp_prime.ne_one)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hT_dvd

private lemma sum_prod_one_add_over_Icc (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Finset.Icc 1 N,
      (∏ p ∈ n.primeFactors ∩ P, (1 + (1 : ℝ) / ((p : ℝ) - 1))) ≤
      (N : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  classical
  -- Rewrite each inner product as a sum over subsets S ⊆ P with ∀ p ∈ S, p ∣ n
  have hinner : ∀ n ∈ Finset.Icc 1 N,
      (∏ p ∈ n.primeFactors ∩ P, (1 + (1 : ℝ) / ((p : ℝ) - 1))) =
        ∑ S ∈ P.powerset,
          if (∀ p ∈ S, p ∣ n) then (∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    rw [Finset.prod_one_add]
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff, Finset.mem_inter,
      Nat.mem_primeFactors]
    constructor
    · intro h
      exact ⟨fun p hp => (h hp).2, fun p hp => (h hp).1.2.1⟩
    · rintro ⟨hSP, hdvd⟩ p hp
      exact ⟨⟨hP p (hSP hp), hdvd p hp, hn0⟩, hSP hp⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  calc
    ∑ S ∈ P.powerset, ∑ n ∈ Finset.Icc 1 N,
        (if ∀ p ∈ S, p ∣ n then ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) else 0)
      = ∑ S ∈ P.powerset,
          (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, p ∣ n)).card : ℝ) *
            (∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ P.powerset,
          ((N : ℝ) / (∏ p ∈ S, (p : ℝ))) * (∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro S hS
        have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_powerset.mp hS hp)
        have hD_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS_prime p hp).pos
        have hsub_filt : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, p ∣ n) ⊆
            (Finset.Icc 1 N).filter (fun n => (∏ p ∈ S, p) ∣ n) := by
          intro n hn
          rw [Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, prod_dvd_of_forall_prime_dvd hS_prime hn.2⟩
        have hcard_le : ((Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, p ∣ n)).card ≤
            N / (∏ p ∈ S, p) :=
          le_trans (Finset.card_le_card hsub_filt) (card_multiples_Icc_le N _ hD_pos)
        have hcard_r : (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, p ∣ n)).card : ℝ) ≤
            (N : ℝ) / (∏ p ∈ S, (p : ℝ)) := by
          have h1 : (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, p ∣ n)).card : ℝ) ≤
              ((N / ∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hcard_le
          have h2 : ((N / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) :=
            Nat.cast_div_le
          rw [Nat.cast_prod] at h2
          exact le_trans h1 h2
        have hprod_nonneg : 0 ≤ ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
          apply Finset.prod_nonneg
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_prime p hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        exact mul_le_mul_of_nonneg_right hcard_r hprod_nonneg
    _ = (N : ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [div_eq_mul_inv, mul_assoc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro p _
        rw [one_div, one_div, ← mul_inv]
    _ = (N : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.prod_one_add]

private lemma sum_telescoping_inv_mul_sub (B N : ℕ) (hB : 1 ≤ B) :
    ∑ k ∈ Finset.Ioc B N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (B : ℝ) := by
  by_cases hBN : N ≤ B
  · have h1 : Finset.Ioc B N = ∅ := Finset.Ioc_eq_empty_of_le hBN
    rw [h1, Finset.sum_empty]
    positivity
  · have htel : ∀ M : ℕ, B ≤ M →
        ∑ k ∈ Finset.Ioc B M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
          1 / (B : ℝ) - 1 / (M : ℝ) := by
      intro M hBM
      induction M, hBM using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        have hIoc : Finset.Ioc B (r + 1) = insert (r + 1) (Finset.Ioc B r) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ihr]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        have hrp0 : (r : ℝ) + 1 ≠ 0 := by linarith
        push_cast
        have hsub : (r : ℝ) + 1 - 1 = (r : ℝ) := by ring
        rw [hsub]
        field_simp
        ring
    rw [htel N (by omega)]
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma prod_one_add_inv_le_exp (B N : ℕ) (hB : 1 ≤ B)
    (P : Finset ℕ) (hP : P ⊆ Finset.Ioc B N) :
    ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp (1 / (B : ℝ)) := by
  calc
    ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply prod_le_prod_of_nonneg
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by
              have := (Finset.mem_Ioc.mp (hP hp)).1
              exact_mod_cast (by omega : 2 ≤ p)
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · intro p _
            linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ k ∈ Finset.Ioc B N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) := by
          apply Real.exp_le_exp.mpr
          apply Finset.sum_le_sum_of_subset_of_nonneg hP
          intro k hk _
          have hk2 : (2 : ℝ) ≤ k := by
            have := (Finset.mem_Ioc.mp hk).1
            exact_mod_cast (by omega : 2 ≤ k)
          have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          positivity
    _ ≤ Real.exp (1 / (B : ℝ)) := Real.exp_le_exp.mpr (sum_telescoping_inv_mul_sub B N hB)

/-! ### Leaf 3: `∑_{q ≡ 1 (mod p)} 1/q = ∞` from Mathlib's `PrimesInAP` -/

private lemma not_summable_one_div_primes_modEq_one (p : ℕ) (hp : p.Prime) :
    ¬ Summable fun n : ℕ =>
      if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro hsum
  have h1unit : IsUnit (1 : ZMod p) := isUnit_one
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound h1unit
  have hnonprime := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod p)
  set C1 : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n) / (n : ℝ)
  -- Since hsum converges, choose N₀ such that tail sum_{n ≥ N₀} f(n) ≤ 1 / (2 * φ p)
  have hφp_pos : (0 : ℝ) < (p.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have htarget_pos : (0 : ℝ) < (p.totient : ℝ)⁻¹ / 2 := by positivity
  have htail_tendsto := hsum.tendsto_atTop_zero
  -- Use Summable.hasSum -> metric/tendsto on partial sums to get finite Finset s with tail ≤ ε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hsum.hasSum ((p.totient : ℝ)⁻¹ / 2) htarget_pos
  -- Bound the tail outside s: for any x ∈ (1, 2], sum_{n ∉ s} Λ_1(n) / n^x ≤ (p.totient⁻¹ / 2) / (x - 1)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0) := by
    intro n; split_ifs <;> positivity
  have htail_sum_le :
      (∑' n : ℕ, if n ∈ s then 0 else (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0)) ≤
        (p.totient : ℝ)⁻¹ / 2 := by
    have hsplit : (∑ n ∈ s, (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0)) +
        (∑' n : ℕ, if n ∈ s then 0 else (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0)) =
        ∑' n : ℕ, (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0) := by
      have hs1 : Summable (fun n : ℕ => if n ∈ s then (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0) else 0) :=
        summable_of_ne_finset_zero (s := s) fun n hn => by simp [hn]
      have hs2 : Summable (fun n : ℕ => if n ∈ s then 0 else (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0)) := by
        refine hsum.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
        split_ifs <;> first | exact le_rfl | positivity
      have hs1_eq : (∑' n : ℕ, if n ∈ s then (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0) else 0) =
          ∑ n ∈ s, (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0) := by
        rw [tsum_eq_sum (s := s) (fun n hn => by simp [hn])]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [← hs1_eq, ← hs1.tsum_add hs2]
      refine tsum_congr fun n => ?_
      split_ifs <;> ring
    have hdist := hs s (Finset.Subset.refl s)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  -- Bound the finite head on s
  set H0 : ℝ := ∑ n ∈ s, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ)
  -- For EVERY x ∈ (1, 2], get contradiction as x → 1⁺!
  have hbound : ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      (p.totient : ℝ)⁻¹ / (x - 1) - C ≤
        H0 + C1 + ((p.totient : ℝ)⁻¹ / 2) / (x - 1) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hxm1 : 0 < x - 1 := by linarith
    have hL := hC hx
    have hs_all : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1 : ZMod p)).trans_lt <| mod_cast hx1
    -- Termwise upper bound on residueClass (1) n / n^x!
    let g1 : ℕ → ℝ := fun n => if n ∈ s then ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ) else 0
    let g2 : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n) / (n : ℝ)
    let g3 : ℕ → ℝ := fun n => (if n ∈ s then 0 else (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0)) / (x - 1)
    have hg1 : Summable g1 := summable_of_ne_finset_zero (s := s) fun n hn => by simp [g1, hn]
    have hg2 : Summable g2 := hnonprime
    have hg3 : Summable g3 := by
      have h2 : Summable (fun n : ℕ => if n ∈ s then 0 else (if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0)) :=
        hsum.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> first | exact le_rfl | positivity)
      exact h2.div_const (x - 1)
    have hterm : ∀ n : ℕ,
        ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ) ^ x ≤
          g1 n + g2 n + g3 n := by
      intro n
      have hrc_nn : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n :=
        ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
      have hg1_nn : 0 ≤ g1 n := by dsimp [g1]; split_ifs <;> positivity
      have hg2_nn : 0 ≤ g2 n := by dsimp [g2]; split_ifs <;> positivity
      have hg3_nn : 0 ≤ g3 n := by dsimp [g3]; split_ifs <;> positivity
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [g1, g2, g3]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ x := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) hx1.le
      by_cases hns : n ∈ s
      · have hle1 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ) ^ x ≤ g1 n := by
          simp only [g1, hns, ↓reduceIte]
          exact div_le_div_of_nonneg_left hrc_nn hn_pos hpow_ge
        linarith
      · by_cases hnp : n.Prime
        · by_cases hmod : (n : ZMod p) = 1
          · -- Prime n ≡ 1 (mod p), n ∉ s: log n / n^x ≤ (n⁻¹) / (x - 1)!
            have hrc_eq : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n = Real.log n := by
              simp [ArithmeticFunction.vonMangoldt.residueClass, hmod, ArithmeticFunction.vonMangoldt_apply_prime hnp]
            have hle3 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ) ^ x ≤ g3 n := by
              simp only [g3, hns, hnp, hmod, and_self, ↓reduceIte, hrc_eq]
              have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnp.one_lt.le)
              have hexp_le : (x - 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (x - 1) := by
                rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
                linarith [Real.add_one_le_exp ((x - 1) * Real.log (n : ℝ))]
              have hpow_split : (n : ℝ) ^ x = (n : ℝ) * (n : ℝ) ^ (x - 1) := by
                rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
                ring_nf
              rw [hpow_split, div_le_div_iff₀ (by positivity) hxm1]
              have : (n : ℝ)⁻¹ * ((n : ℝ) * (n : ℝ) ^ (x - 1)) = (n : ℝ) ^ (x - 1) := by field_simp
              rw [this]
              linarith
            linarith
          · -- Prime n ≢ 1 (mod p): residueClass = 0!
            have hrc_zero : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n = 0 := by
              simp [ArithmeticFunction.vonMangoldt.residueClass, hmod]
            rw [hrc_zero, zero_div]
            linarith
        · -- Non-prime n: bounded by g2 n!
          have hle2 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n / (n : ℝ) ^ x ≤ g2 n := by
            simp only [g2, hnp, ↓reduceIte]
            exact div_le_div_of_nonneg_left hrc_nn hn_pos hpow_ge
          linarith
    have htsum_le := Summable.tsum_le_tsum hterm hs_all ((hg1.add hg2).add hg3)
    rw [(hg1.add hg2).tsum_add hg3, hg1.tsum_add hg2] at htsum_le
    have hg1_sum : ∑' n, g1 n = H0 := by
      rw [tsum_eq_sum (s := s) (fun n hn => by simp [g1, hn])]
      refine Finset.sum_congr rfl fun n hn => by simp [g1, hn]
    have hg3_sum : ∑' n, g3 n ≤ ((p.totient : ℝ)⁻¹ / 2) / (x - 1) := by
      dsimp [g3]
      rw [tsum_div_const]
      exact div_le_div_of_nonneg_right htail_sum_le hxm1.le
    rw [hg1_sum] at htsum_le
    linarith
  -- Pick x = 1 + min 1 ((p.totient⁻¹ / 4) / (|C| + |H0| + |C1| + 1)) ∈ (1, 2] for contradiction!
  set M : ℝ := |C| + |H0| + |C1| + 1
  have hM_pos : 0 < M := by positivity
  set eps : ℝ := min 1 ((p.totient : ℝ)⁻¹ / (4 * M))
  have heps_pos : 0 < eps := lt_min one_pos (by positivity)
  have hx_mem : 1 + eps ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith [min_le_left 1 ((p.totient : ℝ)⁻¹ / (4 * M))]⟩
  have hcontra := hbound (1 + eps) hx_mem
  rw [add_sub_cancel_left] at hcontra
  have h1 : (p.totient : ℝ)⁻¹ / (2 * eps) ≤ C + H0 + C1 := by
    have : (p.totient : ℝ)⁻¹ / eps - ((p.totient : ℝ)⁻¹ / 2) / eps = (p.totient : ℝ)⁻¹ / (2 * eps) := by ring
    linarith
  have h2 : C + H0 + C1 < M := by
    have := le_abs_self C; have := le_abs_self H0; have := le_abs_self C1
    linarith
  have h3 : 2 * M ≤ (p.totient : ℝ)⁻¹ / (2 * eps) := by
    have heps_le : eps ≤ (p.totient : ℝ)⁻¹ / (4 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    have : 2 * M * (2 * eps) = 4 * M * eps := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left heps_le (by positivity : (0 : ℝ) ≤ 4 * M)
    have hsimp : 4 * M * ((p.totient : ℝ)⁻¹ / (4 * M)) = (p.totient : ℝ)⁻¹ := by field_simp
    linarith
  linarith

/-! ### Leaf 4: Block Counting for `{n < N : ¬ p ∣ φ n}` -/

private lemma card_coprime_range_le (N M : ℕ) (hM : 0 < M) :
    ((Finset.range N).filter (fun n => Nat.Coprime n M)).card ≤ (N / M + 1) * M.totient := by
  have hblock : ∀ q : ℕ, ((Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M)).card = M.totient := by
    intro q
    -- Bijection k ↦ q*M + k from {k < M : Coprime k M} to Ico (q*M) ((q+1)*M)
    have heq : (Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M) =
        ((Finset.range M).filter (fun k => Nat.Coprime k M)).image (fun k => q * M + k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hcop⟩
        have h2' : n < q * M + M := by rw [add_mul, one_mul] at h2; exact h2
        refine ⟨n - q * M, ⟨by omega, ?_⟩, by omega⟩
        have hadd : n - q * M + M * q = n := by
          have : q * M ≤ n := h1
          have : q * M = M * q := mul_comm q M
          omega
        rw [← hadd] at hcop
        simpa [Nat.coprime_add_mul_right_left] using hcop
      · rintro ⟨k, ⟨hk, hcop⟩, rfl⟩
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        rw [show q * M + k = k + M * q by ring]
        simpa [Nat.coprime_add_mul_right_left] using hcop
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega)]
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext k; simp [Nat.coprime_comm]
  have hsub : (Finset.range N).filter (fun n => Nat.Coprime n M) ⊆
      (Finset.range (N / M + 1)).biUnion fun q =>
        (Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine Finset.mem_biUnion.mpr ⟨n / M, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hn.1))
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, hn.2⟩
      · have h1 := Nat.div_add_mod n M
        rw [mul_comm] at h1
        omega
      · have h1 := Nat.div_add_mod n M
        have h2 := Nat.mod_lt n hM
        have h3 : (n / M + 1) * M = M * (n / M) + M := by ring
        omega
  calc
    ((Finset.range N).filter (fun n => Nat.Coprime n M)).card
        ≤ ((Finset.range (N / M + 1)).biUnion fun q =>
            (Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.range (N / M + 1),
          ((Finset.Ico (q * M) ((q + 1) * M)).filter (fun n => Nat.Coprime n M)).card :=
          Finset.card_biUnion_le
    _ = ∑ _q ∈ Finset.range (N / M + 1), M.totient := Finset.sum_congr rfl fun q _ => hblock q
    _ = (N / M + 1) * M.totient := by simp

private lemma exists_finset_primes_modEq_one_large_sum (p : ℕ) (hp : p.Prime) (L : ℝ) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ (q : ZMod p) = 1) ∧ L ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := by
  by_contra hall
  push Not at hall
  have hsum : Summable fun n : ℕ =>
      if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0 := by
    refine summable_of_sum_le (c := L) (fun n => by split_ifs <;> positivity) fun s => ?_
    let Q : Finset ℕ := s.filter fun n : ℕ => n.Prime ∧ (n : ZMod p) = 1
    have hQ : ∀ q ∈ Q, q.Prime ∧ (q : ZMod p) = 1 := fun q hq => (Finset.mem_filter.mp hq).2
    have heq : (∑ n ∈ s, if n.Prime ∧ (n : ZMod p) = 1 then (n : ℝ)⁻¹ else 0) =
        ∑ q ∈ Q, (q : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
    rw [heq]
    exact le_of_lt (hall Q hQ)
  exact not_summable_one_div_primes_modEq_one p hp hsum

/-! ### Main Theorem: Erdős Problem #1064 (`JSP-000884`) -/

theorem erdos_1064 : HasDensity {n : ℕ | n.totient > (n - n.totient).totient} 1 := by
  classical
  unfold HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Set δ = min (1/2) (ε / 18), B ≥ ⌈12 / (δ * ε)⌉ + 2
  set δ : ℝ := min (1 / 2) (ε / 18)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ ε / 18 := min_le_right _ _
  set B : ℕ := max 2 (Nat.ceil (12 / (δ * ε)))
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_ge : 12 / (δ * ε) ≤ (B : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 (Nat.ceil (12 / (δ * ε))))
  -- For each prime p ≤ B, pick finite set Q_p of primes ≡ 1 (mod p) with ∑ 1/q ≥ log(4 * (B + 1) / ε)
  set L : ℝ := Real.log (4 * ((B : ℝ) + 1) / ε) + 1
  have hQ_exists : ∀ p : ℕ, p ∈ (Finset.Icc 1 B).filter Nat.Prime →
      ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ (q : ZMod p) = 1) ∧ L ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ :=
    fun p hp => exists_finset_primes_modEq_one_large_sum p (Finset.mem_filter.mp hp).2 L
  let Psmall := (Finset.Icc 1 B).filter Nat.Prime
  let Qmap : (p : ℕ) → p ∈ Psmall → Finset ℕ := fun p hp => (hQ_exists p hp).choose
  let Msum : ℕ := ∑ p ∈ Psmall.attach, ∏ q ∈ Qmap p.1 p.2, q
  -- Choose N₀ large enough so 2/N + Msum/N ≤ ε/6
  set N0 : ℕ := max 2 (Nat.ceil ((6 * ((Msum : ℝ) + 2)) / ε) + 1)
  refine ⟨N0, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Express partialDensity S univ N cleanly in terms of Finset.range N
  set S : Set ℕ := {n : ℕ | n.totient > (n - n.totient).totient}
  have huniv_card : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter, show Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) by ext; simp]
    rw [Set.ncard_coe_finset, Finset.card_range]
  have hS_card : ((S ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n => n ∈ S)).card := by
    rw [Set.inter_univ, show S ∩ Set.Iio N = (((Finset.range N).filter (fun n => n ∈ S) : Finset ℕ) : Set ℕ) by
      ext x; simp [and_comm]]
    rw [Set.ncard_coe_finset]
  -- Bad set: {n < N : n ∉ S} ⊆ {0, 1} ∪ Bad1 ∪ Bad2 ∪ ⋃_{p ∈ Psmall} Bad3(p)
  let Bad0 : Finset ℕ := (Finset.range N).filter (fun n => n < 2)
  let Bad1 : Finset ℕ := (Finset.Icc 1 N).filter (fun n => (n.totient : ℝ) ≤ δ * (n : ℝ))
  let Bad2 : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
      1 + δ ≤ ∏ p ∈ n.primeFactors.filter (fun p => B < p), ((p : ℝ) / ((p : ℝ) - 1)))
  let Bad3 : ℕ → Finset ℕ := fun p => (Finset.range N).filter (fun n => ¬ (p ∣ n.totient))
  have hbad_sub : (Finset.range N).filter (fun n => n ∉ S) ⊆
      Bad0 ∪ Bad1 ∪ Bad2 ∪ Psmall.biUnion Bad3 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    by_cases hn2 : n < 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1, hn2⟩)))
    have hn_ge2 : 2 ≤ n := by omega
    have hn_Icc : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    by_cases h1 : (n.totient : ℝ) ≤ δ * (n : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn_Icc, h1⟩)))
    by_cases h3 : 1 + δ ≤ ∏ p ∈ n.primeFactors.filter (fun p => B < p), ((p : ℝ) / ((p : ℝ) - 1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hn_Icc, h3⟩))
    by_cases h2 : ∀ p, p.Prime → p ≤ B → p ∣ n.totient
    · exfalso
      apply hn.2
      exact totient_sub_totient_lt_of_bounds hn_ge2 hδ_pos (lt_of_not_ge h1) h2 (lt_of_not_ge h3)
    · push Not at h2
      rcases h2 with ⟨p, hp_prime, hp_le, hndvd⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hp_le⟩, hp_prime⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1, hndvd⟩
  -- Bound #Bad0 ≤ 2
  have hBad0_le : (Bad0.card : ℝ) ≤ 2 := by
    have : Bad0 ⊆ Finset.range 2 := fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact_mod_cast this
  -- Bound #Bad1 ≤ 3 * δ * N via Leaf 2!
  have hBad1_le : (Bad1.card : ℝ) ≤ 3 * δ * (N : ℝ) := by
    let Pall := (Finset.Ioc 1 N).filter Nat.Prime
    have hPall_prime : ∀ p ∈ Pall, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have hsum_all := sum_prod_one_add_over_Icc N Pall hPall_prime
    have hexp_le := prod_one_add_inv_le_exp 1 N (le_refl 1) Pall (Finset.filter_subset _ _)
    rw [Nat.cast_one, div_one] at hexp_le
    have he3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
    have hmarkov : (Bad1.card : ℝ) * (1 / δ) ≤
        ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors ∩ Pall, (1 + (1 : ℝ) / ((p : ℝ) - 1))) := by
      have hterm : ∀ n ∈ Bad1, (1 / δ) ≤ ∏ p ∈ n.primeFactors ∩ Pall, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : 0 < n := by omega
        have hpf_sub : n.primeFactors ⊆ Pall := by
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_le := Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_pr.one_lt, le_trans hp_le hn.1.2⟩, hp_pr⟩
        rw [Finset.inter_eq_left.mpr hpf_sub]
        have hprod_eq : (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1))) = (n : ℝ) / (n.totient : ℝ) := by
          have hφ := totient_cast_eq_mul_prod n
          have hφ_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn_pos
          have h1 : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) * (1 + (1 : ℝ) / ((p : ℝ) - 1))) = 1 := by
            apply Finset.prod_eq_one
            intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
          rw [eq_div_iff hφ_pos.ne', hφ]
          calc
            (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
                ((n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹))
              = (n : ℝ) * ((∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) *
                  (∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)))) := by ring
            _ = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) * (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
                  rw [Finset.prod_mul_distrib]
            _ = (n : ℝ) := by rw [h1, mul_one]
        rw [hprod_eq, div_le_div_iff₀ hδ_pos (by exact_mod_cast Nat.totient_pos.mpr hn_pos)]
        linarith
      calc
        (Bad1.card : ℝ) * (1 / δ) = ∑ _n ∈ Bad1, (1 / δ) := by simp
        _ ≤ ∑ n ∈ Bad1, (∏ p ∈ n.primeFactors ∩ Pall, (1 + (1 : ℝ) / ((p : ℝ) - 1))) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors ∩ Pall, (1 + (1 : ℝ) / ((p : ℝ) - 1))) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro n _ _
            apply Finset.prod_nonneg
            intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPall_prime p (Finset.mem_inter.mp hp).2).two_le
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
    have htot_le : (Bad1.card : ℝ) * (1 / δ) ≤ 3 * (N : ℝ) := by
      have := le_trans hmarkov (le_trans hsum_all (mul_le_mul_of_nonneg_left (le_trans hexp_le he3) hN_pos.le))
      linarith
    have hmul := mul_le_mul_of_nonneg_right htot_le hδ_pos.le
    have hsimp : (Bad1.card : ℝ) * (1 / δ) * δ = (Bad1.card : ℝ) := by field_simp
    linarith
  -- Bound #Bad2 ≤ (2 / (B * δ)) * N via Leaf 2!
  have hBad2_le : (Bad2.card : ℝ) ≤ (2 / ((B : ℝ) * δ)) * (N : ℝ) := by
    let Ptail := (Finset.Ioc B N).filter Nat.Prime
    have hPtail_prime : ∀ p ∈ Ptail, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have hsum_tail := sum_prod_one_add_over_Icc N Ptail hPtail_prime
    have hexp_le := prod_one_add_inv_le_exp B N (by omega) Ptail (Finset.filter_subset _ _)
    -- exp(1/B) - 1 ≤ 2/B for B ≥ 2 (since 1/B ≤ 1/2 and exp(t) - 1 ≤ 2t for t ∈ [0, 1/2]!)
    have hexp_sub : Real.exp (1 / (B : ℝ)) - 1 ≤ 2 / (B : ℝ) := by
      have ht0 : 0 ≤ 1 / (B : ℝ) := by positivity
      have ht1 : 1 / (B : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hB_pos (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith
      -- Real.exp_bound': exp t ≤ 1 + t + t^2 for t ∈ [0, 1] (or Real.exp_le_one_add_of_nonpos on -t!)
      -- Elementary: 1 - t ≤ exp(-t) => exp(t) ≤ 1 / (1 - t) = 1 + t / (1 - t) ≤ 1 + 2t for t ≤ 1/2!!
      have hneg := Real.add_one_le_exp (-(1 / (B : ℝ)))
      have h1mt : (1 / 2 : ℝ) ≤ 1 - 1 / (B : ℝ) := by linarith
      have hexp_inv : 1 - 1 / (B : ℝ) ≤ (Real.exp (1 / (B : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; linarith
      have hexp_pos : 0 < Real.exp (1 / (B : ℝ)) := Real.exp_pos _
      have hmul : (1 - 1 / (B : ℝ)) * Real.exp (1 / (B : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hexp_inv hexp_pos.le
        rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
      have hmul2 : (1 - 1 / (B : ℝ)) * (Real.exp (1 / (B : ℝ)) - 1) ≤ 1 / (B : ℝ) := by linarith
      have hhalf : (1 / 2 : ℝ) * (Real.exp (1 / (B : ℝ)) - 1) ≤ (1 - 1 / (B : ℝ)) * (Real.exp (1 / (B : ℝ)) - 1) := by
        have hge0 : 0 ≤ Real.exp (1 / (B : ℝ)) - 1 := by linarith [Real.add_one_le_exp (1 / (B : ℝ))]
        exact mul_le_mul_of_nonneg_right h1mt hge0
      have h2B : (2 : ℝ) * (1 / (B : ℝ)) = 2 / (B : ℝ) := by ring
      linarith
    have hmarkov : (Bad2.card : ℝ) * δ ≤
        ∑ n ∈ Finset.Icc 1 N, ((∏ p ∈ n.primeFactors ∩ Ptail, (1 + (1 : ℝ) / ((p : ℝ) - 1))) - 1) := by
      have hterm : ∀ n ∈ Bad2, δ ≤ (∏ p ∈ n.primeFactors ∩ Ptail, (1 + (1 : ℝ) / ((p : ℝ) - 1))) - 1 := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : 0 < n := by omega
        have heq_set : n.primeFactors ∩ Ptail = n.primeFactors.filter (fun p => B < p) := by
          ext p
          simp only [Finset.mem_inter, Ptail, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨h1, ⟨h2, _⟩, _⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            have hp_pr := Nat.prime_of_mem_primeFactors h1
            have hp_le := Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors h1)
            exact ⟨h1, ⟨h2, le_trans hp_le hn.1.2⟩, hp_pr⟩
        rw [heq_set]
        have hpeq : (∏ p ∈ n.primeFactors.filter (fun p => B < p), (1 + (1 : ℝ) / ((p : ℝ) - 1))) =
            ∏ p ∈ n.primeFactors.filter (fun p => B < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [hpeq]
        linarith [hn.2]
      calc
        (Bad2.card : ℝ) * δ = ∑ _n ∈ Bad2, δ := by simp
        _ ≤ ∑ n ∈ Bad2, ((∏ p ∈ n.primeFactors ∩ Ptail, (1 + (1 : ℝ) / ((p : ℝ) - 1))) - 1) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ((∏ p ∈ n.primeFactors ∩ Ptail, (1 + (1 : ℝ) / ((p : ℝ) - 1))) - 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro n _ _
            have hge1 : 1 ≤ ∏ p ∈ n.primeFactors ∩ Ptail, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
              apply one_le_prod_of_one_le
              intro p hp
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPtail_prime p (Finset.mem_inter.mp hp).2).two_le
              have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
              linarith
            linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hmarkov
    have htot_le : (Bad2.card : ℝ) * δ ≤ (2 / (B : ℝ)) * (N : ℝ) := by
      have h1 : (∑ n ∈ Finset.Icc 1 N, ∏ p ∈ n.primeFactors ∩ Ptail, (1 + (1 : ℝ) / ((p : ℝ) - 1))) - (N : ℝ) ≤
          (N : ℝ) * (Real.exp (1 / (B : ℝ)) - 1) := by
        have := le_trans hsum_tail (mul_le_mul_of_nonneg_left hexp_le hN_pos.le)
        linarith
      have h2 : (N : ℝ) * (Real.exp (1 / (B : ℝ)) - 1) ≤ (N : ℝ) * (2 / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_sub hN_pos.le
      linarith
    rw [show 2 / ((B : ℝ) * δ) * (N : ℝ) = ((2 / (B : ℝ)) * (N : ℝ)) / δ by ring]
    exact (le_div_iff₀ hδ_pos).mpr htot_le
  -- Bound ∑_{p ∈ Psmall} #(Bad3 p) via Leaf 4!
  have hBad3_le : ((Psmall.biUnion Bad3).card : ℝ) ≤ (ε / 4) * (N : ℝ) + (Msum : ℝ) := by
    have hbiu : ((Psmall.biUnion Bad3).card : ℝ) ≤ ∑ p ∈ Psmall.attach, ((Bad3 p.1).card : ℝ) := by
      have h1 : (Psmall.biUnion Bad3).card ≤ ∑ p ∈ Psmall, (Bad3 p).card := Finset.card_biUnion_le
      have h2 : (∑ p ∈ Psmall, (Bad3 p).card) = ∑ p ∈ Psmall.attach, (Bad3 p.1).card :=
        (Finset.sum_attach Psmall (fun p => (Bad3 p).card)).symm
      rw [h2] at h1
      exact_mod_cast h1
    have hper_p : ∀ p ∈ Psmall.attach,
        ((Bad3 p.1).card : ℝ) ≤ (ε / (4 * ((B : ℝ) + 1))) * (N : ℝ) + ((∏ q ∈ Qmap p.1 p.2, q : ℕ) : ℝ) := by
      intro ⟨p, hp⟩ _
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      let Q := Qmap p hp
      have hQ_spec : (∀ q ∈ Q, q.Prime ∧ (q : ZMod p) = 1) ∧ L ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ :=
        (hQ_exists p hp).choose_spec
      let M := ∏ q ∈ Q, q
      have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hQ_spec.1 q hq).1.pos
      have hsub_cop : Bad3 p ⊆ (Finset.range N).filter (fun n => Nat.Coprime n M) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        refine ⟨hn.1, Nat.Coprime.prod_right fun q hq => ?_⟩
        have hq_pr : q.Prime := (hQ_spec.1 q hq).1
        have hq_mod : (q : ZMod p) = 1 := (hQ_spec.1 q hq).2
        refine (Nat.coprime_comm.mp <| hq_pr.coprime_iff_not_dvd.mpr ?_)
        intro hq_dvd
        apply hn.2
        have hp_dvd_qsub : p ∣ q - 1 := by
          have h1 : ((q - 1 : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_sub hq_pr.one_lt.le, hq_mod, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff (q - 1) p).mp h1
        have hφq : q.totient = q - 1 := Nat.totient_prime hq_pr
        exact dvd_trans hp_dvd_qsub (hφq ▸ Nat.totient_dvd_of_dvd hq_dvd)
      have hcard_nat : (Bad3 p).card ≤ (N / M + 1) * M.totient :=
        le_trans (Finset.card_le_card hsub_cop) (card_coprime_range_le N M hM_pos)
      have hcard_r : ((Bad3 p).card : ℝ) ≤ (N : ℝ) * ((M.totient : ℝ) / (M : ℝ)) + (M : ℝ) := by
        have h1 : ((Bad3 p).card : ℝ) ≤ ((N / M : ℕ) : ℝ) * (M.totient : ℝ) + (M.totient : ℝ) := by
          have : ((Bad3 p).card : ℝ) ≤ (((N / M + 1) * M.totient : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          push_cast at this; linarith
        have h2 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
        have h3 : (M.totient : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
        have h4 : ((N / M : ℕ) : ℝ) * (M.totient : ℝ) ≤ (N : ℝ) * ((M.totient : ℝ) / (M : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg M.totient)
          linarith [show (N : ℝ) / (M : ℝ) * (M.totient : ℝ) = (N : ℝ) * ((M.totient : ℝ) / (M : ℝ)) by ring]
        linarith
      -- Bound M.totient / M = ∏_{q ∈ Q} (1 - 1/q) ≤ exp(- ∑ 1/q) ≤ exp(-L) ≤ ε / (4 * (B + 1))!
      have hratio_le : (M.totient : ℝ) / (M : ℝ) ≤ ε / (4 * ((B : ℝ) + 1)) := by
        have hpf_M : M.primeFactors = Q := by
          ext q
          simp only [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq_pr, hq_dvd, _⟩
            obtain ⟨r, hrQ, hqr⟩ := (hq_pr.prime.dvd_finsetProd_iff id).mp hq_dvd
            have hr_pr := (hQ_spec.1 r hrQ).1
            have : q = r := (hr_pr.eq_one_or_self_of_dvd q hqr).resolve_left hq_pr.ne_one
            rwa [this]
          · intro hqQ
            exact ⟨(hQ_spec.1 q hqQ).1, Finset.dvd_prod_of_mem _ hqQ, hM_pos.ne'⟩
        have hM_tot := totient_cast_eq_mul_prod M
        rw [hpf_M] at hM_tot
        have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        have hrat_eq : (M.totient : ℝ) / (M : ℝ) = ∏ q ∈ Q, (1 - (q : ℝ)⁻¹) := by
          rw [hM_tot, mul_div_cancel_left₀ _ hM_pos_r.ne']
        rw [hrat_eq]
        calc
          ∏ q ∈ Q, (1 - (q : ℝ)⁻¹)
              ≤ ∏ q ∈ Q, Real.exp (-(q : ℝ)⁻¹) := by
                apply prod_le_prod_of_nonneg
                · intro q hq
                  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ_spec.1 q hq).1.two_le
                  have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
                  linarith
                · intro q _
                  linarith [Real.add_one_le_exp (-(q : ℝ)⁻¹)]
          _ = Real.exp (∑ q ∈ Q, -(q : ℝ)⁻¹) := (Real.exp_sum _ _).symm
          _ = Real.exp (-(∑ q ∈ Q, (q : ℝ)⁻¹)) := by rw [Finset.sum_neg_distrib]
          _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg hQ_spec.2)
          _ ≤ Real.exp (-Real.log (4 * ((B : ℝ) + 1) / ε)) := by
                apply Real.exp_le_exp.mpr; dsimp [L]; linarith
          _ = ε / (4 * ((B : ℝ) + 1)) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc
        ((Bad3 p).card : ℝ) ≤ (N : ℝ) * ((M.totient : ℝ) / (M : ℝ)) + (M : ℝ) := hcard_r
        _ ≤ (N : ℝ) * (ε / (4 * ((B : ℝ) + 1))) + (M : ℝ) := by
              linarith [mul_le_mul_of_nonneg_left hratio_le hN_pos.le]
        _ = (ε / (4 * ((B : ℝ) + 1))) * (N : ℝ) + (M : ℝ) := by ring
    calc
      ((Psmall.biUnion Bad3).card : ℝ)
          ≤ ∑ p ∈ Psmall.attach, ((Bad3 p.1).card : ℝ) := hbiu
      _ ≤ ∑ p ∈ Psmall.attach, ((ε / (4 * ((B : ℝ) + 1))) * (N : ℝ) + ((∏ q ∈ Qmap p.1 p.2, q : ℕ) : ℝ)) :=
          Finset.sum_le_sum hper_p
      _ = (Psmall.card : ℝ) * ((ε / (4 * ((B : ℝ) + 1))) * (N : ℝ)) + (Msum : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          congr 1
          dsimp [Msum]
          rw [Nat.cast_sum]
      _ ≤ ((B : ℝ) + 1) * ((ε / (4 * ((B : ℝ) + 1))) * (N : ℝ)) + (Msum : ℝ) := by
          have hPcard : (Psmall.card : ℝ) ≤ (B : ℝ) + 1 := by
            have h1 : Psmall.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
            have : (Psmall.card : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1
            linarith
          have hnn : 0 ≤ (ε / (4 * ((B : ℝ) + 1))) * (N : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_right hPcard hnn]
      _ = (ε / 4) * (N : ℝ) + (Msum : ℝ) := by
          have hBp1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
          field_simp
  -- Combine all 4 bad bounds: #Bad ≤ ε * N!
  have hbad_total : (((Finset.range N).filter (fun n => n ∉ S)).card : ℝ) < ε * (N : ℝ) := by
    have hcard_union : (((Finset.range N).filter (fun n => n ∉ S)).card : ℝ) ≤
        (Bad0.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) + ((Psmall.biUnion Bad3).card : ℝ) := by
      have h1 := Finset.card_le_card hbad_sub
      have h2 := Finset.card_union_le (Bad0 ∪ Bad1 ∪ Bad2) (Psmall.biUnion Bad3)
      have h3 := Finset.card_union_le (Bad0 ∪ Bad1) Bad2
      have h4 := Finset.card_union_le Bad0 Bad1
      have : ((Finset.range N).filter (fun n => n ∉ S)).card ≤
          Bad0.card + Bad1.card + Bad2.card + (Psmall.biUnion Bad3).card := by omega
      exact_mod_cast this
    have hterm1 : 3 * δ * (N : ℝ) ≤ (ε / 6) * (N : ℝ) := by nlinarith
    have hterm2 : (2 / ((B : ℝ) * δ)) * (N : ℝ) ≤ (ε / 6) * (N : ℝ) := by
      have hBδ : 12 / ε ≤ (B : ℝ) * δ := by
        have := mul_le_mul_of_nonneg_right hB_ge hδ_pos.le
        have hsimp : 12 / (δ * ε) * δ = 12 / ε := by field_simp
        linarith
      have hdiv : 2 / ((B : ℝ) * δ) ≤ ε / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
        have := mul_le_mul_of_nonneg_right hBδ hε.le
        have hsimp : 12 / ε * ε = 12 := by field_simp
        linarith
      exact mul_le_mul_of_nonneg_right hdiv hN_pos.le
    have hterm4 : 2 + (Msum : ℝ) < (ε / 6) * (N : ℝ) := by
      have hN_gt : (6 * ((Msum : ℝ) + 2)) / ε < (N : ℝ) := by
        have h1 : Nat.ceil ((6 * ((Msum : ℝ) + 2)) / ε) + 1 ≤ N :=
          le_trans (le_max_right _ _) hN
        have h2 : (6 * ((Msum : ℝ) + 2)) / ε ≤ (Nat.ceil ((6 * ((Msum : ℝ) + 2)) / ε) : ℝ) :=
          Nat.le_ceil _
        have h3 : (Nat.ceil ((6 * ((Msum : ℝ) + 2)) / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
        linarith
      have := mul_lt_mul_of_pos_left hN_gt hε
      have hsimp : ε * ((6 * ((Msum : ℝ) + 2)) / ε) = 6 * ((Msum : ℝ) + 2) := by field_simp
      linarith
    linarith
  -- Finish: |partialDensity S univ N - 1| = #Bad / N < ε!
  rw [Real.dist_eq, partialDensity, huniv_card, hS_card]
  have hpart_sum : ((Finset.range N).filter (fun n => n ∈ S)).card +
      ((Finset.range N).filter (fun n => n ∉ S)).card = N := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := fun n => n ∈ S)
    rwa [Finset.card_range] at this
  have hpart_r : (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) +
      (((Finset.range N).filter (fun n => n ∉ S)).card : ℝ) = (N : ℝ) := by exact_mod_cast hpart_sum
  have hdiff_eq : (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) - 1 =
      -((((Finset.range N).filter (fun n => n ∉ S)).card : ℝ) / (N : ℝ)) := by
    field_simp; linarith
  rw [hdiff_eq, abs_neg, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hN_pos).mpr hbad_total


end Erdos1064
