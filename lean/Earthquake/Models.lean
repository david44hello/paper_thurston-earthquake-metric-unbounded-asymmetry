/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Earthquake
open Set Filter Real Finset
open scoped Topology MatrixGroups

def collar (ε : ℝ) : ℝ := arcosh ε⁻¹

def width (u : ℝ) : ℝ := 2*u*(cosh u/sinh u)-2*log (2*sinh u)

def traceX (u : ℝ) : ℝ := 2*cosh u

def traceY (k u t : ℝ) : ℝ := 2*cosh (k*u+t/2)*(cosh u/sinh u)

def shearX (k u t : ℝ) : ℝ := 2*log (traceY k u t/traceY (k+1) u t)

def shearY (k u t : ℝ) : ℝ := 2*log (traceY (k+1) u t/traceX u)

def stretchSolves (k u t a b : ℝ) : Prop :=
  HasDerivAt (fun s : ℝ => shearX k (u+s*a) (t+s*b)) (shearX k u t) 0 ∧
  HasDerivAt (fun s : ℝ => shearY k (u+s*a) (t+s*b)) (shearY k u t) 0

def crossRatio (z : Fin 4 → ℂ) : ℂ :=
  ((z 0-z 2)*(z 1-z 3))/((z 0-z 3)*(z 1-z 2))

def kleinFour : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}

def mobius (g : SL(2,ℤ)) (z : ℂ) : ℂ :=
  ((g 0 0:ℂ)*z+g 0 1)/((g 1 0:ℂ)*z+g 1 1)

def crossingLength (a L : ℝ) : ℝ :=
  2*arsinh (1/sinh (a/4))+2*arsinh (cosh (L/2)/sinh (a/4))

def retractionStretch (a L : ℝ) : ℝ := L*deriv (crossingLength a) L/crossingLength a L


end Earthquake
