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

private def witness (i : Fin 4) : ℚ := ![0,1,3,7] i

private theorem detect : ∀ σ : Equiv.Perm (Fin 4),
    (witness (σ 0)-witness (σ 2))*(witness (σ 1)-witness (σ 3)) /
      ((witness (σ 0)-witness (σ 3))*(witness (σ 1)-witness (σ 2))) =
        (9/7:ℚ) → σ∈kleinFour := by decide +kernel

theorem cross_ratio_kernel (σ : Equiv.Perm (Fin 4)) :
    (∀ z : Fin 4 → ℂ,Function.Injective z → crossRatio (z ∘ σ)=crossRatio z) ↔ σ∈kleinFour := by
  constructor
  · intro all
    let z (i : Fin 4) : ℂ := witness i
    have inj : Function.Injective z := by
      intro i j e; dsimp [z] at e; apply (show Function.Injective witness by decide +kernel); exact_mod_cast e
    have val := all z inj
    have ref : crossRatio z=9/7 := by norm_num [crossRatio,z,witness,Matrix.cons_val]
    rw [ref] at val
    unfold crossRatio at val
    simp only [Function.comp_apply,z] at val
    apply detect; apply Rat.cast_injective (α := ℂ); push_cast; exact val
  · intro h z inj
    simp only [kleinFour,Finset.mem_insert,Finset.mem_singleton] at h
    have ne (i j : Fin 4) (hij : i≠j) : z i-z j≠0 := sub_ne_zero.mpr (inj.ne hij)
    rcases h with rfl|rfl|rfl|rfl
    · rfl
    all_goals norm_num [crossRatio,Function.comp_def,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    all_goals field_simp [ne 0 3 (by decide),ne 1 2 (by decide),ne 3 0 (by decide),ne 2 1 (by decide)] <;> ring


end Earthquake
