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


theorem width_pos (u : ℝ) (hu : 0<u) : 0<width u := by
  have h : 2*sinh u<exp u := by rw [sinh_eq]; linarith [exp_pos (-u)]
  have loglt := log_lt_log (mul_pos zero_lt_two (sinh_pos_iff.mpr hu)) h
  rw [log_exp] at loglt
  have one : 1≤cosh u/sinh u := by rw [le_div_iff₀ (sinh_pos_iff.mpr hu)]; linarith [sinh_lt_cosh u]
  unfold width; nlinarith only [mul_le_mul_of_nonneg_left one hu.le,loglt]

def faceError (u z : ℝ) :=
  log (cosh z)-log (sinh u)-tanh z*(z+width u/2)+(cosh u/sinh u)*u

private theorem expansions (z : ℝ) :
    log (cosh z)=z-log 2+log (1+exp (-(2*z))) ∧ tanh z=1-2*exp (-(2*z))/(1+exp (-(2*z))) := by
  have e : exp (-(2*z))=(exp z)⁻¹*(exp z)⁻¹ := by rw [two_mul,neg_add,exp_add,exp_neg]
  have iden : cosh z=(exp z/2)*(1+exp (-(2*z))) := by rw [cosh_eq,e,exp_neg]; field_simp
  constructor
  · rw [iden,log_mul (by positivity) (by positivity),log_div (exp_pos _).ne' (by norm_num),log_exp]
  · rw [tanh_eq,e,exp_neg]; field_simp; ring

private theorem exp_decay (m : ℕ) : Tendsto (fun z : ℝ => z^m*exp (-(2*z))) atTop (𝓝 0) := by
  have ray : Tendsto (fun z : ℝ => 2*z) atTop atTop := (tendsto_const_mul_atTop_of_pos (by norm_num)).mpr tendsto_id
  have e := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp ray).div_const (2^m)
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using e).congr'
  filter_upwards with z; rw [mul_pow]; field_simp

theorem endpoint_decay (u : ℝ) (hp : 0<u) :
    Tendsto (faceError u) atTop (𝓝 0) ∧ Tendsto (fun z => z*faceError u z) atTop (𝓝 0) ∧
      Tendsto tanh atTop (𝓝 1) := by
  let e (z : ℝ) := exp (-(2*z))
  have zero : Tendsto e atTop (𝓝 0) := by simpa [e] using exp_decay 0
  have one : Tendsto (fun z => z*e z) atTop (𝓝 0) := by simpa [e] using exp_decay 1
  have two : Tendsto (fun z => z^2*e z) atTop (𝓝 0) := exp_decay 2
  have den : Tendsto (fun z => 1+e z) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).add zero
  have lg : Tendsto (fun z => log (1+e z)) atTop (𝓝 0) := by simpa using den.log (by norm_num)
  have zlg : Tendsto (fun z => z*log (1+e z)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ one
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
      exact mul_nonneg hz (log_nonneg (by dsimp [e]; linarith [exp_pos (-(2*z))]))
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
      exact mul_le_mul_of_nonneg_left (by have := log_le_sub_one_of_pos (show 0<1+e z by dsimp [e]; positivity); linarith) hz
  let d := width u/2
  have rep (z : ℝ) : faceError u z=log (1+e z)+2*(z*e z+d*e z)/(1+e z) := by
    have ds : d=(cosh u/sinh u)*u-(log 2+log (sinh u)) := by dsimp [d,width]; rw [log_mul (by norm_num) (sinh_pos_iff.mpr hp).ne']; ring
    change log (cosh z)-log (sinh u)-tanh z*(z+d)+_ = _
    rw [(expansions z).1,(expansions z).2,ds]; dsimp only [e]; field_simp; ring
  have d1 := ((one.add (zero.const_mul d)).const_mul 2).div den (by norm_num)
  have d2 := ((two.add (one.const_mul d)).const_mul 2).div den (by norm_num)
  refine ⟨?_,?_,?_⟩
  · simpa only [Pi.div_apply,funext rep,add_zero,mul_zero,zero_add,zero_div] using lg.add d1
  · apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using zlg.add d2).congr'
    filter_upwards with z; rw [rep]; ring
  · apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((zero.const_mul 2).div den (by norm_num))).congr'
    exact Eventually.of_forall fun z => (expansions z).2.symm


end Earthquake
