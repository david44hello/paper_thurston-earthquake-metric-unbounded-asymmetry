/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Earthquake.Models
public import Earthquake.Decay

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Earthquake
open Set Filter Real Finset
open scoped Topology MatrixGroups


def coth (u : ℝ) := cosh u/sinh u

private def lengthLog (u v : ℝ) := log (cosh v)-log (sinh u)

private theorem shears (k u t : ℝ) (hp : 0<u) :
    shearX k u t=2*(lengthLog u (k*u+t/2)-lengthLog u (k*u+t/2+u)) ∧
    shearY k u t=2*lengthLog u (k*u+t/2+u) := by
  have sp := sinh_pos_iff.mpr hp
  have p : 0<cosh u/sinh u := div_pos (cosh_pos _) sp
  simp only [shearX,shearY,traceX,traceY,show (k+1)*u+t/2=k*u+t/2+u by ring,lengthLog]
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  simp only [log_mul (by positivity : (2:ℝ)≠0) (cosh_pos _).ne',
    log_mul (by positivity : 2*cosh _≠0) p.ne',log_div (cosh_pos _).ne' sp.ne']
  constructor <;> ring

theorem markoff_shears (u t k : ℝ) (hu : 0<u) :
    (traceX u)^2+(traceY k u t)^2+(traceY (k+1) u t)^2=
      traceX u*traceY k u t*traceY (k+1) u t := by
  unfold traceX traceY
  let v := k*u+t/2
  rw [show (k+1)*u+t/2=v+u by dsimp [v]; ring,cosh_add v u]
  change (2*cosh u)^2+(2*cosh v*_)^2+_=_*(2*cosh v*_)*_
  have sp := (sinh_pos_iff.mpr hu).ne'
  have alg : sinh u^2+cosh v^2+(cosh v*cosh u+sinh v*sinh u)^2-
      2*cosh u*cosh v*(cosh v*cosh u+sinh v*sinh u)=0 := by
    ring_nf; rw [cosh_sq u,cosh_sq v]; ring
  field_simp
  nlinarith only [alg]

private theorem shear_system (k u t a b : ℝ) (hp : 0<u) :
    let v := k*u+t/2
    let w := k*a+b/2
    stretchSolves k u t a b ↔
      tanh v*w-coth u*a=lengthLog u v ∧ tanh (v+u)*(w+a)-coth u*a=lengthLog u (v+u) := by
  let v := k*u+t/2
  let w := k*a+b/2
  let U (s : ℝ) := u+s*a
  let Z (s : ℝ) := k*U s+(t+s*b)/2
  have du : HasDerivAt U a 0 := by simpa [U] using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add u
  have dz : HasDerivAt Z w 0 := by
    convert (du.const_mul k).add ((((hasDerivAt_id (0:ℝ)).mul_const b).const_add t).div_const 2) using 1 <;> simp [w,Z,Pi.add_def]
  have ld (z : ℝ → ℝ) (c : ℝ) (h : HasDerivAt z c 0) :
      HasDerivAt (fun s => lengthLog (U s) (z s)) (tanh (z 0)*c-coth u*a) 0 := by
    have e := (h.cosh.log (cosh_pos _).ne').sub (du.sinh.log (by simpa [U] using (sinh_pos_iff.mpr hp).ne'))
    convert e using 1 <;> simp [lengthLog,U,coth,tanh_eq_sinh_div_cosh,Pi.sub_def] <;> ring
  have h0 := ld Z w dz
  have h1 := ld (fun s => Z s+U s) (w+a) (dz.add du)
  have pos : ∀ᶠ s in 𝓝 (0:ℝ),0<U s := continuousAt_const.eventually_lt du.continuousAt (by simpa [U] using hp)
  have x := ((h0.sub h1).const_mul 2).congr_of_eventuallyEq (show _ from pos.mono fun s hs => (shears k (U s) (t+s*b) hs).1)
  have y := (h1.const_mul 2).congr_of_eventuallyEq (show _ from pos.mono fun s hs => (shears k (U s) (t+s*b) hs).2)
  have zv : Z 0=v := by simp [Z,U,v]
  have uv : U 0=u := by simp [U]
  rw [zv,uv] at x y
  dsimp only
  rw [stretchSolves,(shears k u t hp).1,(shears k u t hp).2]
  change (_ ∧ _) ↔ (tanh v*w-coth u*a=_ ∧ tanh (v+u)*(w+a)-coth u*a=_)
  constructor
  · rintro ⟨hx,hy⟩; have xx := x.unique hx; have yy := y.unique hy; exact ⟨by linarith,by linarith⟩
  · rintro ⟨a0,a1⟩
    refine ⟨?_,?_⟩
    · convert x using 1 <;> linarith
    · convert y using 1 <;> linarith

/-- The dimensionless determinant is exactly one for every twist. -/
theorem shear_determinant (v u : ℝ) (hp : 0<u) :
    tanh v*tanh (v+u)+coth u*(tanh (v+u)-tanh v)=1 := by
  have diff := sinh_sub (v+u) v
  rw [add_sub_cancel_left] at diff
  have diff' := cosh_sub (v+u) v
  rw [add_sub_cancel_left] at diff'
  rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,coth]
  field_simp [(cosh_pos v).ne',(cosh_pos (v+u)).ne',(sinh_pos_iff.mpr hp).ne']
  linear_combination (norm := ring_nf) -(cosh u)*diff + (sinh u)*diff'


private def errorAt (u d v : ℝ) := lengthLog u v-tanh v*(v+d)+coth u*u

private theorem signed_errors (u b s : ℝ) (hp : 0<u) (sign : s=1 ∨ s= -1) (l : Filter ℤ)
    (ray : Tendsto (fun k : ℤ => s*(k:ℝ)) l atTop) :
    let v (k : ℤ) := k*u+b
    let E (k : ℤ) := errorAt u (s*(width u/2)) (v k)
    Tendsto E l (𝓝 0) ∧ Tendsto (fun k => k*E k) l (𝓝 0) ∧ Tendsto (fun k => tanh (v k)) l (𝓝 s) := by
  let v (k : ℤ) := k*u+b
  let z (k : ℤ) := s*v k
  obtain ⟨e,ze,th⟩ := endpoint_decay u hp
  have big : Tendsto z l atTop := by
    apply (tendsto_atTop_add_const_right l (s*b) ((tendsto_mul_const_atTop_of_pos hp).mpr ray)).congr'
    filter_upwards with k; unfold z v; ring
  have err (k : ℤ) : errorAt u (s*(width u/2)) (v k)=faceError u (z k) := by
    rcases sign with rfl|rfl <;> simp [errorAt,lengthLog,coth,faceError,z,Real.tanh_neg,Real.cosh_neg] <;> ring
  have zero := e.comp big
  have prod := ze.comp big
  have sc : s*s=1 := by rcases sign with rfl|rfl <;> norm_num
  dsimp only
  change Tendsto (fun k => errorAt u _ (v k)) _ _ ∧ _
  simp_rw [err]
  refine ⟨zero,?_,?_⟩
  · have h := ((prod.const_mul s).sub (zero.const_mul b)).div_const u
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using h).congr'
    filter_upwards with k
    change (s*(z k*faceError u (z k))-b*faceError u (z k))/u=_
    rw [show s*(z k*faceError u (z k))=v k*faceError u (z k) by unfold z; rw [←mul_assoc,←mul_assoc,sc,one_mul]]
    change (v k*faceError u (z k)-b*faceError u (z k))/u=(k:ℝ)*errorAt u _ (v k)
    rw [err k]; dsimp only [v]; field_simp; ring
  · rcases sign with rfl|rfl
    · simpa [z,v,Function.comp_def] using th.comp big
    · simpa only [Function.comp_def,z,v,neg_one_mul,Real.tanh_neg,neg_neg] using (th.comp big).neg

theorem stretch_endpoints (u t : ℝ) (hu : 0<u) :
    0<width u ∧ ∃ a b : ℤ → ℝ,
      (∀ᶠ (k : ℤ) in atTop, stretchSolves k u t (a k) (b k) ∧ ∀ x y,stretchSolves k u t x y → x=a k ∧ y=b k) ∧
      (∀ᶠ (k : ℤ) in atBot, stretchSolves k u t (a k) (b k) ∧ ∀ x y,stretchSolves k u t x y → x=a k ∧ y=b k) ∧
      Tendsto (fun k => (a k,b k)) atTop (𝓝 (u,t+width u)) ∧
      Tendsto (fun k => (a k,b k)) atBot (𝓝 (u,t-width u)) := by
  let v (k : ℤ) := (k:ℝ)*u+t/2
  let p (k : ℤ) := tanh (v k)
  let q (k : ℤ) := tanh (v k+u)
  let L (k : ℤ) := lengthLog u (v k)
  let M (k : ℤ) := lengthLog u (v k+u)
  let C := coth u
  let A (k : ℤ) := p k*M k-q k*L k
  let W (k : ℤ) := (q k-C)*L k+C*M k
  let B (k : ℤ) := 2*(W k-(k:ℝ)*A k)
  have det (k : ℤ) : p k*q k+C*(q k-p k)=1 := shear_determinant _ _ hu
  have exactSol (k : ℤ) : stretchSolves k u t (A k) (B k) ∧
      ∀ x y,stretchSolves k u t x y → x=A k ∧ y=B k := by
    rw [show stretchSolves k u t (A k) (B k) ↔ _ from shear_system k u t (A k) (B k) hu]
    have vel : (k:ℝ)*A k+B k/2=W k := by dsimp only [B]; ring
    rw [vel]
    constructor
    · change (p k*W k-C*A k=L k) ∧ q k*(W k+A k)-C*A k=M k
      dsimp only [W,A]; constructor
      · linear_combination L k*det k
      · linear_combination M k*det k
    · intro x y h; rw [show stretchSolves k u t x y ↔ _ from shear_system k u t x y hu] at h
      let w := (k:ℝ)*x+y/2
      change p k*w-C*x=L k ∧ q k*(w+x)-C*x=M k at h
      have ax : x=A k := by dsimp only [A]; linear_combination p k*h.2-q k*h.1-x*det k
      have wx : w=W k := by dsimp only [W]; linear_combination (q k-C)*h.1+C*h.2-w*det k
      refine ⟨ax,?_⟩; dsimp only [B]; rw [←ax,←wx]; dsimp only [w]; ring
  have ends (s : ℝ) (sg : s=1 ∨ s= -1) (l : Filter ℤ) (ray : Tendsto (fun k : ℤ => s*(k:ℝ)) l atTop) :
      Tendsto (fun k => (A k,B k)) l (𝓝 (u,t+s*width u)) := by
    let d := s*(width u/2)
    let E (k : ℤ) := errorAt u d (v k)
    let F (k : ℤ) := errorAt u d (v k+u)
    obtain ⟨e,ke,tp⟩ := signed_errors u (t/2) s hu sg l ray
    obtain ⟨f,kf,tq⟩ := signed_errors u (t/2+u) s hu sg l ray
    simp only [←add_assoc] at f kf tq
    change Tendsto E l (𝓝 0) at e
    change Tendsto F l (𝓝 0) at f
    change Tendsto (fun k : ℤ => (k:ℝ)*E k) l (𝓝 0) at ke
    change Tendsto (fun k : ℤ => (k:ℝ)*F k) l (𝓝 0) at kf
    change Tendsto p l (𝓝 s) at tp
    change Tendsto q l (𝓝 s) at tq
    have av (k : ℤ) : A k=u+(p k*F k-q k*E k) := by
      change p k*M k-q k*L k=u+(p k*(M k-q k*(v k+u+d)+C*u)-q k*(L k-p k*(v k+d)+C*u))
      linear_combination u*det k
    have wv (k : ℤ) : W k=v k+d+((q k-C)*E k+C*F k) := by
      change _=v k+d+((q k-C)*(L k-p k*(v k+d)+C*u)+C*(M k-q k*(v k+u+d)+C*u))
      dsimp only [W]; linear_combination (v k+d)*det k
    have bv (k : ℤ) : B k=(t+s*width u)+2*(((q k-C)*E k+C*F k)-
        (p k*((k:ℝ)*F k)-q k*((k:ℝ)*E k))) := by dsimp only [B]; rw [av,wv]; dsimp only [v,d]; ring
    have a := (tendsto_const_nhds (x := u)).add ((tp.mul f).sub (tq.mul e))
    have b := (tendsto_const_nhds (x := t+s*width u)).add
      (((((tq.sub_const C).mul e).add (f.const_mul C)).sub ((tp.mul kf).sub (tq.mul ke))).const_mul 2)
    exact (show Tendsto A l (𝓝 u) by simpa [funext av] using a).prodMk_nhds
      (show Tendsto B l (𝓝 (t+s*width u)) by simpa [funext bv] using b)
  refine ⟨width_pos u hu,A,B,Eventually.of_forall exactSol,Eventually.of_forall exactSol,?_,?_⟩
  · simpa using ends 1 (.inl rfl) atTop (by simpa using (tendsto_intCast_atTop_atTop (R := ℝ)))
  · simpa [sub_eq_add_neg] using ends (-1) (.inr rfl) atBot (by simpa [Function.comp_def] using
      ((tendsto_intCast_atTop_atTop (R := ℝ)).comp (tendsto_neg_atBot_atTop (G := ℤ))))

end Earthquake
