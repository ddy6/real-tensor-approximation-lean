import ATG.Shared.HeadSpec
import ATG.SkewBasis
import ATG.SkewKernel

/-! Changes of coordinates for the projected crossed score. -/
namespace ATG.Shared
open Matrix Head Compression
open scoped Kronecker
noncomputable section

def flat (A : Three) : Grid → ℝ := fun ij => A ij.1 ij.2
def skew (a b : ℝ) : Three := !![0,a,0; -b,0,0; 0,0,0]
def changeP (P : Big) (U V : Three) := (U ⊗ₖ V)ᵀ * P * (U ⊗ₖ V)
def cut : Three := 1-vecMulVec (unit 2) (unit 2)

def ChangeBasis : Prop := ∀ (P : Big) (U V : Three), Projector P 2 → Uᵀ*U = 1 → Vᵀ*V = 1 →
  Projector (changeP P U V) 2 ∧
  (∀ C E : Three, score ((1-P)*cross C E) =
    score ((1-changeP P U V)*cross (Uᵀ*C*V) (Vᵀ*E*U))) ∧
  (∀ Z : Three, P *ᵥ flat Z = 0 → changeP P U V *ᵥ flat (Uᵀ*Z*V) = 0)

def SkewCoords : Prop := ∀ (c : Vec) (H : Three), (∀ i, 0 < c i) → Hᵀ = -H →
  energy (diagonal c*H) = 1 →
  ∃ (U V : Three) (a b d t : ℝ), Uᵀ*U = 1 ∧ Vᵀ*V = 1 ∧ 0 < b ∧ b ≤ a ∧
    a^2+b^2 = 1 ∧ t ≠ 0 ∧
    Uᵀ*diagonal c*V*cut = d • D a b ∧ Uᵀ*(diagonal c*H)*V = t • skew a b

def FactorP : Prop := ∀ (P : Big), Projector P 2 → ∃ X : Basis2, Xᵀ*X = 1 ∧ X*Xᵀ = P

def CutScore : Prop := ∀ (P : Big) (C E : Three) (a b d : ℝ), Projector P 2 →
  0 < b → b ≤ a → a^2+b^2 = 1 → C*cut = d • D a b → P *ᵥ flat (skew a b) = 0 →
  score ((1-P)*cross C E) ≤ 4

def DiagScore : Prop := ∀ (P : Big) (c : Vec) (E : Three), Projector P 2 →
  (∀ i, 0 < c i) → score ((1-P)*cross (diagonal c) E) ≤ 4

def GeneralScore : Prop := ∀ (P : Big) (C E : Three), Projector P 2 →
  score ((1-P)*cross C E) ≤ 4
end
end ATG.Shared
