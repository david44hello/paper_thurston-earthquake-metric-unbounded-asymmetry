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

theorem tanh_monotone : Monotone tanh := by
  intro x y h
  rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have v := sinh_nonneg_iff.mpr (sub_nonneg.mpr h)
  rw [sinh_sub] at v; linarith

private theorem root_inv (ε : ℝ) (hp : 0<ε) :
    √(ε⁻¹^2-1)=√(1-ε^2)/ε := by
  rw [show ε⁻¹^2-1=(1-ε^2)/ε^2 by field_simp,Real.sqrt_div' _ (sq_nonneg ε),sqrt_sq hp.le]

theorem collar_identities (ε : ℝ) (hp : 0<ε) (hs : ε<1) :
    cosh (collar ε)=ε⁻¹ ∧ tanh (collar ε)=√(1-ε^2) := by
  have i : 1<ε⁻¹ := by rw [one_lt_inv₀ hp]; exact hs
  refine ⟨cosh_arcosh i.le,?_⟩
  rw [collar,tanh_arcosh i.le,root_inv _ hp]; field_simp

theorem collar_dilation (ε : ℝ) (hε : 0<ε) (small : ε<1) :
    HasDerivAt (fun t : ℝ => log (collar (ε-t)/collar ε))
      (1/(ε*√(1-ε^2)*collar ε)) 0 ∧
    ∀ r : ℝ,|r|≤collar ε →
      deriv (fun t : ℝ => log ((ε-t)*cosh (r*collar (ε-t)/collar ε))) 0 ≤ 0 := by
  let R := collar ε
  let q := √(1-ε^2)
  have qp : 0<q := sqrt_pos_of_pos (by nlinarith [mul_pos hε (sub_pos.mpr small)])
  have invgt : 1<ε⁻¹ := (one_lt_inv₀ hε).mpr small
  have rp : 0<R := arcosh_pos invgt
  have e : HasDerivAt (fun t : ℝ => ε-t) (-1) 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_sub ε
  have i := e.inv (by simpa using hε.ne')
  have c := (hasDerivAt_arcosh (show (ε-0)⁻¹∈Set.Ioi (1:ℝ) by simpa using invgt)).comp 0 i
  have rad : HasDerivAt (fun t : ℝ => collar (ε-t)) (1/(ε*q)) 0 := by
    simp only [sub_zero,neg_neg,root_inv _ hε] at c
    change HasDerivAt _ ((q/ε)⁻¹*(1/ε^2)) _ at c
    suffices h : 1/(ε*q)=(q/ε)⁻¹*(1/ε^2) by rw [h]; exact c
    field_simp
  have radial := (rad.div_const R).log (by simp [R,rp.ne',show collar ε≠0 from rp.ne'])
  refine ⟨?_,?_⟩
  · change HasDerivAt _ (1/(ε*q*R)) _
    simp only [sub_zero] at radial; change HasDerivAt _ (1/(ε*q)/R/(R/R)) _ at radial
    rw [div_self rp.ne',div_one,div_div] at radial; exact radial
  intro r hr
  have t := ((rad.const_mul r).div_const R).cosh
  have ang := (e.mul t).log (by exact mul_ne_zero (by simpa using hε.ne') (cosh_pos _).ne')
  simp only [Pi.mul_apply,sub_zero] at ang
  change deriv (fun t : ℝ => log ((ε-t)*cosh (r*collar (ε-t)/R))) 0≤0
  rw [ang.deriv]
  have scale : r*collar ε/R=r := by change r*R/R=r; field_simp
  rw [scale]
  have tan : r*tanh r ≤ R*q := by
    have h : |r| *tanh |r| ≤ R*tanh R := mul_le_mul hr (tanh_monotone hr)
      (by simpa using tanh_monotone (abs_nonneg r)) rp.le
    have tR := (collar_identities ε hε small).2
    change tanh R=q at tR; rw [tR] at h
    rcases le_or_gt 0 r with h'|h'
    · simpa [abs_of_nonneg h'] using h
    · simpa [abs_of_neg h',Real.tanh_neg] using h
  rw [tanh_eq_sinh_div_cosh,←mul_div_assoc,div_le_iff₀ (cosh_pos _)] at tan
  apply div_nonpos_of_nonpos_of_nonneg _ (mul_pos hε (cosh_pos _)).le
  change -1*cosh r+(ε*(sinh r*(r*(1/(ε*q))/R)))≤0
  field_simp; nlinarith only [tan]

theorem collar_divergence :
    Tendsto (fun ε : ℝ => √(1-ε^2)*collar ε/log (2/ε)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ => √(1-ε^2)*collar ε) (𝓝[>] 0) atTop := by
  let l := 𝓝[>] (0:ℝ)
  have small : Tendsto (fun x : ℝ => √(1-x^2)) l (𝓝 1) := by
    have c : Continuous (fun x : ℝ => √(1-x^2)) := by fun_prop
    simpa [l] using (c.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have inv : Tendsto (fun x : ℝ => 2/x) l atTop := by
    simp only [div_eq_mul_inv]; exact (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_inv_nhdsGT_zero
  have big : Tendsto (fun x : ℝ => log (2/x)) l atTop :=
    tendsto_log_atTop.comp inv
  have remn : Tendsto (fun x : ℝ => log ((1+√(1-x^2))/2)) l (𝓝 0) := by
    have seq := (tendsto_const_nhds (x := (1:ℝ))).add small |>.div_const 2
    have one : Tendsto (fun x : ℝ => (1+√(1-x^2))/2) l (𝓝 1) := by convert seq using 1 <;> norm_num
    simpa using one.log (by norm_num)
  have ident (x : ℝ) (hx : 0<x) : collar x=log (2/x)+log ((1+√(1-x^2))/2) := by
    rw [collar,arcosh,root_inv _ hx,←log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have ratio : Tendsto (fun x : ℝ => collar x/log (2/x)) l (𝓝 1) := by
    have e := tendsto_const_nhds (x := (1:ℝ)) |>.add (remn.div_atTop big)
    apply (show Tendsto (fun x : ℝ => 1+log ((1+√(1-x^2))/2)/log (2/x)) l (𝓝 1) by simpa using e).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), big.eventually_gt_atTop 0] with x hx hlog
    rw [ident x hx]; field_simp
  constructor
  · simpa [←mul_div_assoc] using small.mul ratio
  · apply small.pos_mul_atTop (by norm_num)
    apply (big.atTop_add remn).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with x hx
    exact (ident x hx).symm


end Earthquake
