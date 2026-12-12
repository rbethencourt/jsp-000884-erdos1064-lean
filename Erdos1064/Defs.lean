module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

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

end Erdos1064
