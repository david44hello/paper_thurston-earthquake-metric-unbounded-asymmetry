/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Earthquake.Models

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Earthquake
open Set Filter Real Finset
open scoped Topology MatrixGroups

theorem twist_cube {n : ℕ} (R E r : ℝ) (hr : 0≤r) (room : r+E≤R)
    (v : (Fin n → Bool) → Fin n → ℝ)
    (approx : ∀ σ i,|v σ i-(if σ i then R else -R)|≤E) :
    {x : Fin n → ℝ | ∀ i, |x i|≤r} ⊆ convexHull ℝ (Set.range v) := by
  classical
  intro x hx
  by_contra h
  obtain ⟨f,c,sep,lt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range v))
    ((Set.finite_range v).isCompact_convexHull ℝ).isClosed h
  let a (i : Fin n) := f (Pi.single i 1)
  let σ (i : Fin n) := decide (0≤a i)
  have rep (y : Fin n → ℝ) : f y=∑ i,y i*a i := by
    have eq : y=∑ i,y i • Pi.single i (1:ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    conv_lhs => rw [eq,map_sum]
    apply sum_congr rfl; intro i _; simp [a]
  have ge (i : Fin n) : x i*a i≤v σ i*a i := by
    have approx' := abs_le.mp (approx σ i)
    have box := abs_le.mp (hx i)
    by_cases hi : 0≤a i
    · simp [σ,hi] at approx'
      exact mul_le_mul_of_nonneg_right (by linarith) hi
    · simp [σ,hi] at approx'
      exact mul_le_mul_of_nonpos_right (by linarith) (le_of_not_ge hi)
  have e := sep (v σ) (subset_convexHull ℝ _ ⟨σ,rfl⟩)
  rw [rep] at e lt; linarith only [sum_le_sum (s := univ) (fun i _ => ge i),e,lt]


end Earthquake
