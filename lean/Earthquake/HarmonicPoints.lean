/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Earthquake.Sphere

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Earthquake
open Set Filter Real Finset
open scoped Topology MatrixGroups


/-- The six relabelings acting on the ordered four-point moduli coordinate. -/
def anharmonic (k : Fin 6) (x : ℂ) : ℂ :=
  ![x,1-x,x⁻¹,x/(x-1),(1-x)⁻¹,(x-1)/x] k

private def reps : Fin 6 → Equiv.Perm (Fin 4) :=
  ![1,Equiv.swap 1 2,Equiv.swap 2 3,Equiv.swap 1 3,
    Equiv.swap 1 2*Equiv.swap 2 3,Equiv.swap 2 3*Equiv.swap 1 2]

theorem cross_ratio_anharmonic (σ : Equiv.Perm (Fin 4)) :
    ∃ k : Fin 6, ∀ z : Fin 4 → ℂ,Function.Injective z →
      crossRatio (z ∘ σ)=anharmonic k (crossRatio z) := by
  have cosets : ∀ σ : Equiv.Perm (Fin 4), ∃ g∈kleinFour,∃ k,σ=g*reps k := by decide +kernel
  obtain ⟨g,hg,k,rfl⟩ := cosets σ
  refine ⟨k,?_⟩
  intro z hz
  let q := z ∘ g
  have inj : Function.Injective q := hz.comp g.injective
  rw [←(cross_ratio_kernel g).mpr hg z hz]
  change crossRatio (q ∘ reps k)=anharmonic k (crossRatio q)
  let A := (q 0-q 2)*(q 1-q 3)
  let B := (q 0-q 3)*(q 1-q 2)
  let C := (q 0-q 1)*(q 3-q 2)
  have nz (a b : Fin 4) (ne : a≠b) : q a-q b≠0 := sub_ne_zero.mpr (inj.ne ne)
  have a0 : A≠0 := mul_ne_zero (nz _ _ (by decide)) (nz _ _ (by decide))
  have b0 : B≠0 := mul_ne_zero (nz _ _ (by decide)) (nz _ _ (by decide))
  have c0 : C≠0 := mul_ne_zero (nz _ _ (by decide)) (nz _ _ (by decide))
  have one : 1-crossRatio q=C/B := by change 1-A/B=C/B; field_simp; dsimp [A,B,C]; ring
  have neg : crossRatio q-1= -C/B := by rw [←neg_sub]; rw [one]; ring
  have val : crossRatio q=A/B := rfl
  fin_cases k
  · change ((q 0-q 2)*(q 1-q 3))/((q 0-q 3)*(q 1-q 2))=crossRatio q
    rfl
  · change ((q 0-q 1)*(q 2-q 3))/((q 0-q 3)*(q 2-q 1))=1-crossRatio q
    simp only [one,neg,val,A,B,C]
    field_simp [nz 0 1 (by decide), nz 0 2 (by decide), nz 0 3 (by decide), nz 1 0 (by decide), nz 1 2 (by decide), nz 1 3 (by decide), nz 2 0 (by decide), nz 2 1 (by decide), nz 2 3 (by decide), nz 3 0 (by decide), nz 3 1 (by decide), nz 3 2 (by decide)] <;> ring
  · change ((q 0-q 3)*(q 1-q 2))/((q 0-q 2)*(q 1-q 3))=(crossRatio q)⁻¹
    simp only [one,neg,val,A,B,C]
    field_simp [nz 0 1 (by decide), nz 0 2 (by decide), nz 0 3 (by decide), nz 1 0 (by decide), nz 1 2 (by decide), nz 1 3 (by decide), nz 2 0 (by decide), nz 2 1 (by decide), nz 2 3 (by decide), nz 3 0 (by decide), nz 3 1 (by decide), nz 3 2 (by decide)] <;> ring
  · change ((q 0-q 2)*(q 3-q 1))/((q 0-q 1)*(q 3-q 2))=crossRatio q/(crossRatio q-1)
    rw [neg,val]; dsimp only [A,B,C]
    field_simp [nz 0 1 (by decide), nz 0 2 (by decide), nz 0 3 (by decide), nz 1 0 (by decide), nz 1 2 (by decide), nz 1 3 (by decide), nz 2 0 (by decide), nz 2 1 (by decide), nz 2 3 (by decide), nz 3 0 (by decide), nz 3 1 (by decide), nz 3 2 (by decide)] <;> ring
  · change ((q 0-q 3)*(q 2-q 1))/((q 0-q 1)*(q 2-q 3))=(1-crossRatio q)⁻¹
    rw [one]; dsimp only [A,B,C]
    field_simp [nz 0 1 (by decide), nz 0 2 (by decide), nz 0 3 (by decide), nz 1 0 (by decide), nz 1 2 (by decide), nz 1 3 (by decide), nz 2 0 (by decide), nz 2 1 (by decide), nz 2 3 (by decide), nz 3 0 (by decide), nz 3 1 (by decide), nz 3 2 (by decide)] <;> ring
  · change ((q 0-q 1)*(q 3-q 2))/((q 0-q 2)*(q 3-q 1))=(crossRatio q-1)/crossRatio q
    simp only [one,neg,val,A,B,C]
    field_simp [nz 0 1 (by decide), nz 0 2 (by decide), nz 0 3 (by decide), nz 1 0 (by decide), nz 1 2 (by decide), nz 1 3 (by decide), nz 2 0 (by decide), nz 2 1 (by decide), nz 2 3 (by decide), nz 3 0 (by decide), nz 3 1 (by decide), nz 3 2 (by decide)] <;> ring

private def multiplier (k : Fin 6) (x : ℂ) : ℂ :=
  ![1,-1,-1/x^2,-1/(x-1)^2,1/(1-x)^2,1/x^2] k

private theorem differential (k : Fin 6) (x : ℂ) (x0 : x≠0) (x1 : x≠1) :
    HasDerivAt (anharmonic k) (multiplier k x) x := by
  have one := hasDerivAt_id x
  have sub := one.sub_const 1
  have neg := one.const_sub 1
  have n : x-1≠0 := sub_ne_zero.mpr x1
  have m : 1-x≠0 := sub_ne_zero.mpr x1.symm
  fin_cases k
  · exact one
  · exact neg
  · exact one.inv x0
  · change HasDerivAt (fun v : ℂ => v/(v-1)) (-1/(x-1)^2) x
    convert one.div sub n using 1 <;> first | rfl | simp [id_eq]
  · change HasDerivAt (fun v : ℂ => (1-v)⁻¹) (1/(1-x)^2) x
    convert neg.inv m using 1 <;> first | rfl | simp
  · change HasDerivAt (fun v : ℂ => (v-1)/v) (1/x^2) x
    convert sub.div one x0 using 1 <;> first | rfl | simp [id_eq]

/-- In the punctured cross-ratio plane the fixed points with antipodal
derivative are precisely the three orderings of the harmonic quadruple. -/
theorem harmonic_square_points (x : ℂ) (x0 : x≠0) (x1 : x≠1) :
    (∃ k : Fin 6,anharmonic k x=x ∧ HasDerivAt (anharmonic k) (-1) x) ↔
      x= -1 ∨ x=1/2 ∨ x=2 := by
  have anti (k : Fin 6) : HasDerivAt (anharmonic k) (-1) x ↔ multiplier k x= -1 :=
    ⟨fun h => (differential k x x0 x1).unique h, fun h => h ▸ differential k x x0 x1⟩
  simp_rw [anti]
  constructor
  · rintro ⟨k,f,d⟩
    fin_cases k <;> norm_num [anharmonic,multiplier,Matrix.cons_val] at f d
    · right; left; linear_combination -f/2
    · left; have t : 1=x*x := by field_simp [x0] at f; linear_combination f
      exact (mul_eq_zero.mp (show (x-1)*(x+1)=0 by linear_combination -t)).resolve_left (sub_ne_zero.mpr x1) |> fun h => by linear_combination h
    · right; right; have e := (div_eq_iff (sub_ne_zero.mpr x1)).mp f
      apply mul_left_cancel₀ x0; linear_combination -e
    · field_simp [sub_ne_zero.mpr x1.symm] at f d
      exfalso; apply x1; linear_combination f-d
    · field_simp [x0] at f d; exfalso; apply x0; linear_combination f+d
  · rintro (rfl|rfl|rfl)
    · exact ⟨2,by norm_num [anharmonic,multiplier,Matrix.cons_val]⟩
    · exact ⟨1,by norm_num [anharmonic,multiplier,Matrix.cons_val]⟩
    · exact ⟨3,by norm_num [anharmonic,multiplier,Matrix.cons_val]⟩


end Earthquake
