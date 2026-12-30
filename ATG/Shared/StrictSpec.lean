import ATG.Shared.Projected

/-! Equality cases in the shared-projector argument. -/
namespace ATG.Shared
open Matrix Head Compression
noncomputable section

namespace HeadData
variable (f : HeadData)
def Thin : Prop := ∀ (i : J) (k j : I), k ≠ 2 → j ≠ 2 → f.X (k,j) i = 0
def Level (h : Vec) : Prop := f.loss h = 0 ∧ f.W.trace = 2
def Best (E : Three) (h : Vec) : Prop := score ((1-f.P)*cross f.dx E) + q f.S h = 3
end HeadData

def LevelBound : Prop := ∀ (f : HeadData) (E : Three) (h : Vec), f.Good →
  norm2 h = 1 → f.Best E h → f.Level h

def AxisBound : Prop := ∀ (f : HeadData) (h : Vec), f.Good → norm2 h = 1 → f.Level h →
  h 0 = 0 ∧ h 1 = 0 ∧ f.Thin

def DeficitBound : Prop := ∀ f : HeadData, f.Good → f.W.trace = 2 →
  0 < f.delta ∧ f.delta < f.S.trace ∧ (∀ i : J, f.X (2,2) i = 0)

def HeadBest : Prop := ∀ (f : HeadData) (E : Three) (h : Vec), f.Good → f.Thin →
  f.Level h → 0 < f.delta → f.Best E h →
  ∃ γ : ℝ, E = diagonal ![f.a,f.b,γ] ∧ f.delta*γ = -f.w 2

def tailMat (r : ℝ) : Three := diagonal ![0,0,r]
def tail (f : HeadData) (r : ℝ) (E : Three) := (1-f.P)*cross (tailMat r) E

def TailBest : Prop := ∀ (f : HeadData) (r γ : ℝ), f.Good → f.Thin →
  (∀ i : J, f.X (2,2) i = 0) →
  score (tail f r (diagonal ![f.a,f.b,γ])) = 1+f.S.trace →
  r*γ = 1 ∧ r*γ-r*f.w 2 = 1+f.S.trace

def StrictCut : Prop := ∀ (P : Big) (C E : Three) (a b d : ℝ), Projector P 2 →
  0 < b → b ≤ a → a^2+b^2 = 1 → C*cut = d • D a b → P *ᵥ flat (skew a b) = 0 →
  score ((1-P)*cross C E) < 4
end
end ATG.Shared
