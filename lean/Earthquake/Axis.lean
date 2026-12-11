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


private theorem tanh_id_bound (x : ℝ) (hx : 0≤x) : tanh x≤x := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => s-tanh s) (1-1/(cosh t)^2) t := by
    have div := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
    have e := (hasDerivAt_id t).sub div
    rw [←sq,←sq,cosh_sq_sub_sinh_sq] at e
    simpa only [tanh_eq_sinh_div_cosh,Pi.sub_def,Pi.div_def,id_eq] using e
  have m : Monotone (fun s : ℝ => s-tanh s) := by
    apply monotone_of_deriv_nonneg (fun t => (d t).differentiableAt); intro t
    rw [(d t).deriv,sub_nonneg,div_le_one (by positivity)]; nlinarith [one_le_cosh t,sq_nonneg (cosh t-1)]
  simpa using m hx

private theorem tanh_bound_exp (x C : ℝ) (h : exp (2*x)≤C) (hc : 0<C) :
    tanh x≤(C-1)/(C+1) := by
  rw [tanh_eq,div_le_div_iff₀ (add_pos (exp_pos _) (exp_pos _)) (by linarith)]
  have e : exp x*exp x≤C := by simpa [two_mul,exp_add] using h
  rw [exp_neg]; field_simp; nlinarith only [e]

theorem crossing_angle_bound (u : ℝ) (hu : 0≤u) :
    1+(2.05-u/2)*tanh (u/2) ≤ 1.995 := by
  let x := u/2
  have xp : 0≤x := by dsimp [x]; positivity
  have t0 : 0≤tanh x := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr xp) (cosh_pos _).le
  change 1+(2.05-x)*tanh x≤1.995
  by_cases small : x≤0.75
  · have m := mul_le_mul_of_nonneg_left (tanh_id_bound x xp) (by linarith : 0≤2.05-x)
    nlinarith only [m,mul_nonneg (show 0≤0.75-x by linarith) (show 0≤1.30-x by linarith)]
  by_cases med : x≤1
  · have e : exp (2*x)≤7.5 := by
      apply (exp_le_exp.mpr (by linarith : 2*x≤1+1)).trans
      rw [exp_add]; nlinarith [exp_one_lt_d9, sq_nonneg (2.71828182847-exp 1), exp_pos 1,
        mul_self_le_mul_self (exp_pos 1).le (le_of_lt exp_one_lt_d9)]
    have b := tanh_bound_exp x 7.5 e (by norm_num)
    have m := mul_le_mul_of_nonneg_left b (by linarith : 0≤2.05-x)
    norm_num at m; linarith
  by_cases mid : x≤1.1
  · have e : exp (2*x)≤27 := by
      apply (exp_le_exp.mpr (by linarith : 2*x≤1+1+1)).trans
      rw [exp_add,exp_add]; have : exp 1≤3 := by linarith [exp_one_lt_d9]
      calc exp 1*exp 1*exp 1 ≤ 3*3*3 := by gcongr
           _ = _ := by norm_num
    have b := tanh_bound_exp x 27 e (by norm_num)
    have m := mul_le_mul_of_nonneg_left b (by linarith : 0≤2.05-x)
    norm_num at m; linarith
  by_cases last : x≤2.05
  · have m := mul_le_mul_of_nonneg_left (tanh_lt_one x).le (sub_nonneg.mpr last); linarith
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (show 2.05-x≤0 by linarith) t0]


end Earthquake
