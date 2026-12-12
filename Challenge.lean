module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formal Statement: JSP-000884 / Erdős Problem #1064 (Luca–Pomerance 2002)

Self-contained Mathlib-only formal statement matching
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/1064.lean`
and `FormalConjecturesForMathlib/Data/Set/Density.lean`.
-/

@[expose] public section

open Filter Nat
open scoped Topology

namespace Erdos1064

/-- Partial natural density of `S` relative to `A` inside `Set.Iio b`. -/
noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Natural density of `S` relative to `A`. -/
def HasDensity (S : Set ℕ) (α : ℝ) (A : Set ℕ := Set.univ) : Prop :=
  Tendsto (fun (b : ℕ) => partialDensity S A b) atTop (𝓝 α)

/--
Erdős Problem #1064 (`JSP-000884`, Luca–Pomerance 2002):
The set of natural numbers `n` satisfying `φ n > φ (n - φ n)` has natural density `1`.
-/
theorem erdos_1064 : HasDensity {n : ℕ | n.totient > (n - n.totient).totient} 1 := by
  sorry

end Erdos1064
