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


/-- Regular at a cusped second cuff. The two cosh sums are the
right-angled hexagon numerator plus and minus the sinh product. -/
def pantsOffset (a b c s η : ℝ) : ℝ :=
  log ((1+exp s)/(exp a-1)) +
    η/2*log ((cosh (c/2)+cosh ((a+b)/2))/(cosh (c/2)+cosh ((a-b)/2)))

theorem hexagon_offset (a b c s η : ℝ) (ha : 0<a) (hb : 0<b) :
    let X := (cosh (c/2)+cosh (a/2)*cosh (b/2))/(sinh (a/2)*sinh (b/2))
    pantsOffset a b c s η=log ((1+exp s)/(exp a-1))+η/2*log ((X+1)/(X-1)) := by
  dsimp only
  have den := mul_pos (sinh_pos_iff.mpr (show 0<a/2 by positivity)) (sinh_pos_iff.mpr (show 0<b/2 by positivity))
  have pos := add_pos (cosh_pos (c/2)) (cosh_pos ((a-b)/2))
  have eq₁ := cosh_add (a/2) (b/2)
  have eq₂ := cosh_sub (a/2) (b/2)
  rw [←add_div] at eq₁; rw [←sub_div] at eq₂
  unfold pantsOffset; congr 3
  rw [div_add_one den.ne',div_sub_one den.ne',div_div_div_cancel_right₀ den.ne']
  rw [eq₁,eq₂]; congr 1 <;> ring

private def radialLog (x y : ℝ) := (x*sinh x+y*sinh y)/(cosh x+cosh y)

private theorem logpair (x y : ℝ) :
    HasDerivAt (fun t : ℝ => log (cosh (x*exp t)+cosh (y*exp t))) (radialLog x y) 0 := by
  have h := ((((hasDerivAt_exp 0).const_mul x).cosh).add (((hasDerivAt_exp 0).const_mul y).cosh)).log
    (by exact (add_pos (cosh_pos _) (cosh_pos _)).ne')
  simpa [radialLog,mul_comm,Pi.add_apply] using h

private theorem small_cosh (x : ℝ) (hx : |x|≤1/2) : cosh x≤2 := by
  have e : exp (1/2:ℝ)≤2 := by
    rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp]; linarith [log_two_gt_d9]
  rw [cosh_eq]
  have h := abs_le.mp hx; have a := exp_le_exp.mpr h.2; have b := exp_le_exp.mpr (show -x≤1/2 by linarith)
  linarith

private theorem pair_le (x y : ℝ) (hx : |x|≤1/2) (hy : |y|≤1/2) :
    |radialLog x y|≤1/2 := by
  have term (z : ℝ) (h : |z|≤1/2) : |z*sinh z|≤(1/2)*cosh z := by
    rw [abs_mul]; exact mul_le_mul h (abs_le.mpr ⟨by have := sinh_lt_cosh (-z); simp at this; linarith, (sinh_lt_cosh z).le⟩)
      (abs_nonneg _) (by norm_num)
  unfold radialLog; rw [abs_div,abs_of_pos (add_pos (cosh_pos _) (cosh_pos _)),div_le_iff₀ (add_pos (cosh_pos _) (cosh_pos _))]
  linarith [abs_add_le (x*sinh x) (y*sinh y),term x hx,term y hy]

private theorem logpair_diff (x y z : ℝ) (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) :
    |log (cosh x+cosh y)-log (cosh x+cosh z)| ≤ 1 := by
  have box (p q : ℝ) (hp : |p|≤1/2) (hq : |q|≤1/2) :
      log (cosh x+cosh p)-log (cosh x+cosh q) ≤ 1 := by
    rw [←log_div (add_pos (cosh_pos _) (cosh_pos _)).ne' (add_pos (cosh_pos _) (cosh_pos _)).ne']
    have bound : (cosh x+cosh p)/(cosh x+cosh q)≤2 := by
      rw [div_le_iff₀ (add_pos (cosh_pos _) (cosh_pos _))]; linarith [small_cosh p hp,one_le_cosh q,one_le_cosh x]
    exact (log_le_log (div_pos (add_pos (cosh_pos _) (cosh_pos _)) (add_pos (cosh_pos _) (cosh_pos _))) bound).trans (by linarith [log_two_lt_d9])
  exact abs_le.mpr ⟨by linarith [box z y hz hy],box y z hy hz⟩

/-- Lemma 4.2(3). Here s is the homogeneous pants shear s_ca.
The estimate includes b=0 and c=0. -/
theorem pants_radial_estimate (a b c s η : ℝ) (ha : 0<a) (a₁ : a≤1/2)
    (hb : 0≤b) (b₁ : b≤1/2) (hc : 0≤c) (c₁ : c≤1/2) (hs : |s|≤3/4) (hη : |η|≤1) :
    let f := fun t : ℝ => pantsOffset (a*exp t) (b*exp t) (c*exp t) (s*exp t) η
    DifferentiableAt ℝ f 0 ∧ |f 0-deriv f 0-log (2/a)-1|≤5 := by
  let x := c/2
  let y := (a+b)/2
  let z := (a-b)/2
  have xb : |x|≤1/2 := abs_le.mpr (by dsimp [x]; constructor <;> linarith)
  have yb : |y|≤1/2 := abs_le.mpr (by dsimp [y]; constructor <;> linarith)
  have zb : |z|≤1/2 := abs_le.mpr (by dsimp [z]; constructor <;> linarith)
  have ap : 0<exp a-1 := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  let U := log (1+exp s)-log (exp a-1)
  let V := log (cosh x+cosh y)-log (cosh x+cosh z)
  let A := s*exp s/(1+exp s)-a*exp a/(exp a-1)
  let B := radialLog x y-radialLog x z
  let f (t : ℝ) := pantsOffset (a*exp t) (b*exp t) (c*exp t) (s*exp t) η
  have rep (t : ℝ) : f t=log (1+exp (s*exp t))-log (exp (a*exp t)-1)+
      η/2*(log (cosh (x*exp t)+cosh (y*exp t))-log (cosh (x*exp t)+cosh (z*exp t))) := by
    dsimp [f,pantsOffset,x,y,z]
    rw [log_div (by positivity) (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha (exp_pos _)))).ne',
      log_div (add_pos (cosh_pos _) (cosh_pos _)).ne' (add_pos (cosh_pos _) (cosh_pos _)).ne']
    congr 3 <;> ring_nf
  have dpos := (((hasDerivAt_exp 0).const_mul s).exp.const_add 1).log (by positivity)
  have dneg := (((hasDerivAt_exp 0).const_mul a).exp.sub_const 1).log (by simpa using ap.ne')
  have df : HasDerivAt f (A+η/2*B) 0 := by
    rw [funext rep]; convert (dpos.sub dneg).add (((logpair x y).sub (logpair x z)).const_mul (η/2)) using 1
    simp [A,B]; ring
  have f0 : f 0=U+η/2*V := by simp [rep,U,V]
  change DifferentiableAt ℝ f 0 ∧ _
  refine ⟨df.differentiableAt,?_⟩
  change |f 0-deriv f 0-log (2/a)-1|≤5
  rw [f0,df.deriv]
  have expA : exp a≤2 := (exp_le_exp.mpr a₁).trans (by rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp]; linarith [log_two_gt_d9])
  have slope : 1≤(exp a-1)/a ∧ (exp a-1)/a≤exp a := by
    constructor
    · rw [le_div_iff₀ ha]; linarith [add_one_le_exp a]
    · rw [div_le_iff₀ ha]; have e := add_one_le_exp (-a); rw [exp_neg] at e; field_simp at e; linarith
  have la : 0≤log ((exp a-1)/a) ∧ log ((exp a-1)/a)≤a :=
    ⟨log_nonneg slope.1,by simpa using log_le_log (div_pos ap ha) slope.2⟩
  have ls : |log ((1+exp s)/2)|≤3/4 := by
    have e₁ := exp_le_exp.mpr (abs_le.mp hs).2
    have e₂ := exp_le_exp.mpr (abs_le.mp hs).1
    apply abs_le.mpr; constructor
    · rw [←exp_le_exp,exp_log (by positivity)]; linarith [show exp (-(3/4):ℝ)≤1 by rw [exp_le_one_iff]; norm_num]
    · rw [←exp_le_exp,exp_log (by positivity)]; linarith [show 1≤exp (3/4:ℝ) by rw [one_le_exp_iff]; norm_num]
  have ub : |U-log (2/a)|≤5/4 := by
    rw [log_div ap.ne' ha.ne'] at la; rw [log_div (by positivity) (by norm_num)] at ls
    dsimp only [U]; rw [log_div (by norm_num) ha.ne']; exact abs_le.mpr (by have := abs_le.mp ls; constructor <;> linarith)
  have aq : 1≤a*exp a/(exp a-1) ∧ a*exp a/(exp a-1)≤2 := by
    have e := (div_le_iff₀ ha).mp slope.2; have le := (le_div_iff₀ ha).mp slope.1
    constructor <;> first | apply (le_div_iff₀ ap).mpr | apply (div_le_iff₀ ap).mpr
    · linarith
    · nlinarith only [le,mul_le_mul_of_nonneg_left expA ha.le]
  have asmall : |s*exp s/(1+exp s)|≤3/4 := by
    rw [abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by positivity : 0<1+exp s),div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (exp_pos s).le]
  have ab : |A+1|≤7/4 := by dsimp only [A]; have := abs_le.mp asmall; exact abs_le.mpr (by constructor <;> linarith)
  have vb := logpair_diff x y z xb yb zb
  have bb : |B|≤1 := by
    unfold B; linarith only [abs_sub (radialLog x y) (radialLog x z),pair_le x y xb yb,pair_le x z xb zb]
  have err : U+η/2*V-(A+η/2*B)-log (2/a)-1=(U-log (2/a))-(A+1)+η/2*(V-B) := by ring
  rw [err]
  have sz : |η/2|≤1/2 := by rw [abs_div]; norm_num; linarith
  have tail : |η/2*(V-B)|≤1 := by
    rw [abs_mul]
    have h : |V-B|≤2 := by change |V|≤1 at vb; linarith only [abs_sub V B,vb,bb]
    nlinarith only [mul_le_mul sz h (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)]
  linarith only [abs_add_le ((U-log (2/a))-(A+1)) (η/2*(V-B)),abs_sub (U-log (2/a)) (A+1),ub,ab,tail]


end Earthquake
