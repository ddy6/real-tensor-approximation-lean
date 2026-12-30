import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-! Dot products for the two probes of the skew plane. -/
namespace ATG.PTest
open Matrix
noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def N (c x : Vec) := (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ x)

def val (c e : Vec) (U W : Mat) (x : Vec) :=
  (diagonal c *ᵥ x) ⬝ᵥ (W *ᵥ (diagonal e *ᵥ (U *ᵥ x)))

def p2 (c e : Vec) (U : Mat) (x : Vec) := N c x * N e (U *ᵥ x)

def rho (e : Vec) (U : Mat) (x y : Vec) :=
  ((diagonal e *ᵥ (U *ᵥ x)) ⬝ᵥ (diagonal e *ᵥ (U *ᵥ y)))^2 /
    (N e (U *ᵥ x) * N e (U *ᵥ y))

end
end ATG.PTest
