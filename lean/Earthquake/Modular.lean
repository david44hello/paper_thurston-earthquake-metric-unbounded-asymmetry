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

open UpperHalfPlane ModularGroup
open scoped Modular
private def factor (g : SL(2,ℤ)) (z : UpperHalfPlane) : ℂ := (g 1 0:ℂ)*(z:ℂ)+g 1 1

private theorem as_denom (g : SL(2,ℤ)) (z : UpperHalfPlane) : denom g z=factor g z := by
  simp [ModularGroup.denom_apply,factor]

private theorem prod_factor (g h : SL(2,ℤ)) (z : UpperHalfPlane) :
    factor (g*h) z=factor g (h • z)*factor h z := by
  have e := denom_cocycle_σ (g : GL (Fin 2) ℝ) (h : GL (Fin 2) ℝ) z
  simp only [UpperHalfPlane.σ, Matrix.SpecialLinearGroup.det_coe, ite_true] at e
  simpa [←as_denom,ModularGroup.sl_moeb,UpperHalfPlane.σ] using e

private theorem factor_ne (g : SL(2,ℤ)) (z : UpperHalfPlane) : factor g z≠0 :=
  as_denom g z ▸ denom_ne_zero g z

theorem mobius_derivative (g : SL(2,ℤ)) (z : UpperHalfPlane) :
    HasDerivAt (mobius g) (1/((g 1 0:ℂ)*(z:ℂ)+g 1 1)^2) (z:ℂ) := by
  have det : (g 0 0:ℂ)*g 1 1-(g 0 1:ℂ)*g 1 0=1 := by
    exact_mod_cast (show g 0 0*g 1 1-g 0 1*g 1 0=1 by simpa only [Matrix.det_fin_two] using g.property)
  have numD := ((hasDerivAt_id (z:ℂ)).const_mul (g 0 0:ℂ)).add_const (g 0 1:ℂ)
  have denD := ((hasDerivAt_id (z:ℂ)).const_mul (g 1 0:ℂ)).add_const (g 1 1:ℂ)
  have der := numD.div denD (factor_ne g z)
  simp only [id_eq,mul_one] at der
  have v : (g 0 0:ℂ)*((g 1 0:ℂ)*(z:ℂ)+g 1 1)-((g 0 0:ℂ)*(z:ℂ)+g 0 1)*(g 1 0:ℂ)=1 := by linear_combination det
  rw [v] at der; exact der

private theorem twist (g h : SL(2,ℤ)) (z : UpperHalfPlane) (fixed : g • z=z) :
    (h*g*h⁻¹) • (h • z)=h • z ∧ factor (h*g*h⁻¹) (h • z)=factor g z := by
  constructor
  · simp [mul_smul,fixed]
  · have a := prod_factor (h*g*h⁻¹) h z
    rw [show h*g*h⁻¹*h=h*g by group,prod_factor h g,fixed] at a
    exact mul_right_cancel₀ (factor_ne h z) (a.symm.trans (mul_comm ..))

private theorem sq_factor (g : SL(2,ℤ)) (z : UpperHalfPlane) :
    HasDerivAt (mobius g) (-1) (z:ℂ) ↔ (factor g z)^2= -1 := by
  have e := mobius_derivative g z
  change HasDerivAt _ (1/(factor g z)^2) _ at e
  constructor
  · intro d; have q := (div_eq_iff (pow_ne_zero 2 (factor_ne g z))).mp (e.unique d); linear_combination q
  · intro h; simpa [h] using e

private theorem reduced_square (g : SL(2,ℤ)) (z : UpperHalfPlane) (red : z∈𝒟)
    (anti : (factor g z)^2= -1) : z=UpperHalfPlane.I := by
  have roots : factor g z=Complex.I ∨ factor g z= -Complex.I := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (anti.trans Complex.I_sq.symm)
  have re0 : (g 1 0:ℝ)*z.re+g 1 1=0 := by
    rcases roots with h|h <;> simpa [factor,Complex.add_re,Complex.mul_re] using congrArg Complex.re h
  have im1 : ((g 1 0:ℝ)*z.im)^2=1 := by
    rcases roots with h|h <;> have e := congrArg Complex.im h <;> simp [factor,Complex.add_im,Complex.mul_im] at e <;> rw [e] <;> norm_num
  have lb := three_le_four_mul_im_sq_of_mem_fd red
  have one : (g 1 0:ℤ)=1 ∨ (g 1 0:ℤ)= -1 := by
    have bound : (g 1 0:ℝ)^2≤4/3 := by nlinarith only [im1,mul_le_mul_of_nonneg_left lb (sq_nonneg (g 1 0:ℝ))]
    have small : (g 1 0:ℤ)^2<2 := by exact_mod_cast (show (g 1 0:ℝ)^2<2 by linarith)
    have ne : (g 1 0:ℤ)≠0 := by intro e; simp [e] at im1
    by_contra! no
    rcases lt_or_gt_of_ne ne with h|h
    · have : g 1 0 ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0≤ -2-g 1 0 by omega) (show 0≤ -2-g 1 0 by omega)]
    · have : 2≤g 1 0 := by omega
      nlinarith [sq_nonneg (g 1 0-2)]
  have two := abs_le.mp red.2
  rcases one with c|c <;> simp [c] at re0 im1 <;>
    have d : (g 1 1:ℤ)=0 := by
      have l : (-1:ℝ)<g 1 1 := by linarith
      have r : (g 1 1:ℝ)<1 := by linarith
      have l' : (-1:ℤ)<g 1 1 := by exact_mod_cast l
      have r' : (g 1 1:ℤ)<1 := by exact_mod_cast r
      omega
  all_goals
    rw [d] at re0
    apply UpperHalfPlane.ext; apply Complex.ext
    · simp at re0; simpa using re0
    · change z.im=1; rcases im1 with h|h <;> linarith [z.im_pos]

theorem torus_square_orbit (z : UpperHalfPlane) :
    (∃ g : SL(2,ℤ), g • z=z ∧ HasDerivAt (mobius g) (-1) (z:ℂ)) ↔
      ∃ h : SL(2,ℤ), z=h • UpperHalfPlane.I := by
  constructor
  · rintro ⟨g,f,d⟩
    obtain ⟨h,red⟩ := exists_smul_mem_fd z
    have eq := (twist g h z f).2
    have e := reduced_square (h*g*h⁻¹) (h • z) red (eq ▸ (sq_factor g z).mp d)
    exact ⟨h⁻¹,by rw [←e,inv_smul_smul]⟩
  · rintro ⟨h,rfl⟩
    have fixed : ModularGroup.S • UpperHalfPlane.I=UpperHalfPlane.I := by
      rw [ModularGroup.stabilizer_I]; simp
    obtain ⟨f,e⟩ := twist ModularGroup.S h UpperHalfPlane.I fixed
    exact ⟨_,f,(sq_factor ..).mpr (by rw [e,←as_denom,ModularGroup.denom_S]; exact Complex.I_sq)⟩

theorem torus_action_kernel (g : SL(2,ℤ)) :
    (∀ z : UpperHalfPlane,g • z=z) ↔ g=1 ∨ g= -1 := by
  constructor
  · intro h
    let z : UpperHalfPlane := ⟨2*Complex.I,by norm_num⟩
    have mem : z∈𝒟ᵒ := by constructor <;> norm_num [z,Complex.normSq_apply]
    exact eq_one_or_neg_one_of_mem_fdo_mem_fdo mem ((h z).symm ▸ mem)
  · rintro (rfl|rfl) z <;> simp


end Earthquake
