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

private theorem scale_zero : Tendsto (fun a : ℝ => (sinh (a/4))⁻¹) atTop (𝓝[>] 0) := by
  have ray : Tendsto (fun a : ℝ => a/4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have neg := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ray)
  have grow : Tendsto (fun a : ℝ => sinh (a/4)) atTop atTop := by
    simp only [sinh_eq]
    exact (tendsto_exp_atTop.comp ray |>.atTop_add neg.neg).atTop_div_const (by norm_num)
  exact tendsto_inv_atTop_nhdsGT_zero.comp grow

private theorem arsinh_linear (c : ℝ) : Tendsto (fun t : ℝ => arsinh (c*t)/t) (𝓝[>] 0) (𝓝 c) := by
  have h := ((hasDerivAt_id (0:ℝ)).const_mul c).arsinh
  have q := h.tendsto_slope_zero_right
  simpa [div_eq_mul_inv,mul_comm] using q

theorem crossing_length_derivative (a L : ℝ) :
    HasDerivAt (crossingLength a)
      ((1/sinh (a/4))*sinh (L/2)/√(1+(cosh (L/2)/sinh (a/4))^2)) L := by
  have h := (((hasDerivAt_id L).div_const 2).cosh.div_const (sinh (a/4))).arsinh
  have z := (h.const_mul 2).const_add (2*arsinh (1/sinh (a/4)))
  unfold crossingLength; convert z using 1 <;> simp [smul_eq_mul] <;> ring

theorem retraction_blowup :
    (∀ L : ℝ,0<L → Tendsto (fun a => retractionStretch a L) atTop (𝓝 (L/2*tanh (L/4)))) ∧
    ∀ M : ℝ, ∃ L : ℝ, 0<L ∧ ∀ᶠ a in atTop, M<retractionStretch a L := by
  have lim (L : ℝ) (lp : 0<L) : Tendsto (fun a => retractionStretch a L) atTop (𝓝 (L/2*tanh (L/4))) := by
    let c := cosh (L/2)
    let t (a : ℝ) := (sinh (a/4))⁻¹
    have small := tendsto_nhds_of_tendsto_nhdsWithin scale_zero
    have scaled : Tendsto (fun a => arsinh (t a)/t a+arsinh (c*t a)/t a) atTop (𝓝 (1+c)) := by
      simpa [t,Function.comp_def] using ((arsinh_linear 1).add (arsinh_linear c)).comp scale_zero
    have root : Tendsto (fun a => √(1+(c*t a)^2)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).add (((tendsto_const_nhds (x := c)).mul small).pow 2)
      simpa [t] using h.sqrt
    have rhs := (tendsto_const_nhds (x := L*sinh (L/2))).div (root.mul (scaled.const_mul 2)) (by dsimp [c]; positivity)
    have half : sinh (L/2)/(1+c)=tanh (L/4) := by
      unfold c; rw [show L/2=L/4+L/4 by ring,sinh_add,cosh_add,tanh_eq_sinh_div_cosh]
      field_simp; nlinarith only [cosh_sq_sub_sinh_sq (L/4)]
    have v : L*sinh (L/2)/(1*(2*(1+c)))=L/2*tanh (L/4) := by rw [←half]; field_simp
    rw [v] at rhs
    apply rhs.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with a ap
    have tn : t a≠0 := inv_ne_zero (sinh_pos_iff.mpr (by positivity)).ne'
    unfold retractionStretch; rw [(crossing_length_derivative a L).deriv]; unfold crossingLength
    have eq : cosh (L/2)/sinh (a/4)=c*t a := by rfl
    rw [eq,one_div]; change L*sinh (L/2)/(_*(2*(_/t a+_/t a)))=L*(t a*sinh (L/2)/_)/(2*arsinh (t a)+2*arsinh (c*t a))
    rw [←add_div,mul_div_assoc',mul_div_assoc',div_div_eq_mul_div,←mul_add,div_mul_eq_div_div]
    ring
  refine ⟨lim,?_⟩
  intro M
  have ray : Tendsto (fun L : ℝ => L/4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have neg : Tendsto (fun L : ℝ => exp (-(L/4+L/4))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ray.atTop_add_atTop ray))
  have tan : Tendsto (fun L : ℝ => tanh (L/4)) atTop (𝓝 1) := by
    have q := ((tendsto_const_nhds (x := (1:ℝ))).sub neg).div ((tendsto_const_nhds (x := (1:ℝ))).add neg) (by norm_num)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using q).congr'
    filter_upwards with L; dsimp
    rw [tanh_eq,exp_add,exp_neg]; field_simp <;> ring
  have grow : Tendsto (fun L : ℝ => L/2*tanh (L/4)) atTop atTop :=
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)).atTop_mul_pos (by norm_num) tan
  obtain ⟨L,hL,gt⟩ := ((eventually_gt_atTop (0:ℝ)).and (grow.eventually_gt_atTop M)).exists
  exact ⟨L,hL,(lim L hL).eventually_const_lt gt⟩


end Earthquake
