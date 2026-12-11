/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Earthquake.Collar

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Earthquake
open Set Filter Real Finset
open scoped Topology MatrixGroups


/-- The radial collar rescaling contracts every circle direction. In
the warped product metric its full Lipschitz factor is R(b)/R(a),
attained on each nonzero radial tangent. -/
theorem warped_collar_stretch (a b : ℝ) (hb : 0<b) (ba : b≤a) (ha : a<1)
    (r ξ θ : ℝ) (inside : |r|≤collar a) :
    let K := collar b/collar a
    b*cosh (K*r) ≤ a*cosh r ∧
      (K*ξ)^2+(b*cosh (K*r)*θ)^2 ≤ K^2*(ξ^2+(a*cosh r*θ)^2) := by
  let K := collar b/collar a
  have ap := hb.trans_le ba
  have A : 0<collar a := arcosh_pos ((one_lt_inv₀ ap).mpr ha)
  have B : collar a≤collar b := (arcosh_le_arcosh (inv_pos.mpr ap) (inv_pos.mpr hb)).mpr (inv_anti₀ hb ba)
  have kp : 1≤K := (le_div_iff₀ A).mpr (by simpa using B)
  have k0 : 0<K := lt_of_lt_of_le zero_lt_one kp
  let f (x : ℝ) := log (cosh (K*x))-log (cosh x)
  have d (x : ℝ) : HasDerivAt f (K*tanh (K*x)-tanh x) x := by
    have p := (((hasDerivAt_id x).const_mul K).cosh.log (cosh_pos _).ne').sub ((hasDerivAt_cosh x).log (cosh_pos _).ne')
    simpa only [f,Pi.sub_def,id_eq,mul_one,tanh_eq_sinh_div_cosh,mul_div_assoc,mul_comm (sinh (K*x)) K] using p
  have mon : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).differentiableAt.differentiableWithinAt)
    intro x hx; rw [(d x).deriv]
    have xp : 0≤x := interior_subset hx
    have le : x≤K*x := by nlinarith only [mul_le_mul_of_nonneg_right kp xp]
    have tn : 0≤tanh (K*x) := by simpa using tanh_monotone (xp.trans le)
    nlinarith only [tanh_monotone le,mul_le_mul_of_nonneg_right kp tn]
  have atR : K*collar a=collar b := div_mul_cancel₀ _ A.ne'
  have bound := mon (abs_nonneg r) A.le inside
  change log (cosh (K*|r|))-log (cosh |r|)≤log (cosh (K*collar a))-log (cosh (collar a)) at bound
  rw [atR,(collar_identities b hb (ba.trans_lt ha)).1,(collar_identities a ap ha).1,
    ←log_div (cosh_pos _).ne' (cosh_pos _).ne',←log_div (inv_pos.mpr hb).ne' (inv_pos.mpr ap).ne',
    log_le_log_iff (div_pos (cosh_pos _) (cosh_pos _)) (div_pos (inv_pos.mpr hb) (inv_pos.mpr ap))] at bound
  have even : cosh (K*|r|)=cosh (K*r) := by rcases le_or_gt 0 r with h|h <;> simp [abs_of_nonneg,abs_of_neg,h,mul_neg]
  rw [even,Real.cosh_abs] at bound
  have angular : b*cosh (K*r)≤a*cosh r := by field_simp at bound; linarith
  refine ⟨angular,?_⟩
  have scaled : b*cosh (K*r)≤K*(a*cosh r) := angular.trans (by nlinarith only [mul_le_mul_of_nonneg_right kp (mul_pos ap (cosh_pos r)).le])
  have sq := mul_self_le_mul_self (mul_pos hb (cosh_pos _)).le scaled
  nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg θ)]


end Earthquake
