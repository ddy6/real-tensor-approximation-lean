import ATG.Shared.PlaneSpec
import ATG.Shared.ColumnSchur
import ATG.Shared.HeadBridge

/-! Coordinates for the missed skew plane. The two crossed factors may
depend on one another. Only the first is diagonal on this plane. -/
namespace ATG.Shared
open Matrix Head Compression
open scoped Kronecker
noncomputable section

abbrev I := Fin 3
abbrev J := Fin 2
abbrev Vec := I → ℝ
abbrev Grid := I × I
abbrev Big := Matrix Grid Grid ℝ
abbrev Basis2 := Matrix Grid J ℝ
abbrev Four := J × J

def D (a b : ℝ) : Three := diagonal ![a,b,0]
def unit (i : I) : Vec := Pi.single i 1
def q (S : Three) (x : Vec) := x ⬝ᵥ (S *ᵥ x)
def norm2 {ι : Type} [Fintype ι] (x : ι → ℝ) := x ⬝ᵥ x

structure HeadData where
  a : ℝ
  b : ℝ
  X : Basis2

namespace HeadData
variable (f : HeadData)
def Good : Prop := 0 < f.b ∧ f.b ≤ f.a ∧ f.a^2+f.b^2 = 1 ∧ f.Xᵀ*f.X = 1 ∧
  ∀ i : J, f.a*f.X (0,1) i = f.b*f.X (1,0) i
def P := f.X*f.Xᵀ
def V : Matrix I Four ℝ := Matrix.of fun k ij => f.X (k,ij.2.castSucc) ij.1
def m : Four → ℝ := fun ij => (if ij.2 = 0 then f.a else f.b) * f.X (ij.2.castSucc,2) ij.1
def S := f.V*f.Vᵀ
def w := f.V *ᵥ f.m
def delta := 1-norm2 f.m
def W := f.S + f.delta⁻¹ • vecMulVec f.w f.w
def loss (h : Vec) := f.S.trace - q f.S h
def value (x : Vec) (t : ℝ) := norm2 (f.Vᵀ *ᵥ x + t • f.m) - t^2
def dx := D f.a f.b
def tx := 1-weight (f.b^2)
end HeadData

def TraceInput : Prop := ∀ f : HeadData, f.Good →
  0 ≤ f.delta ∧ norm2 f.w ≤ (2-f.S.trace)*f.delta ∧ f.S.trace ≤ 2

def CapInput : Prop := ∀ f : HeadData, f.Good → ∀ (x : Vec) (t : ℝ),
  f.value x t ≤ q (cap (f.b^2)) x

def ColumnInput : Prop := ∀ f : HeadData, f.Good → ∀ h : Vec, norm2 h = 1 →
  ∀ u v m n : ℝ, f.value ![u,1,0] m + f.value ![v,0,1] n ≤
    2+f.loss h+(1+f.b^2)*(u^2+v^2)

def Updated : Prop := ∀ f : HeadData, f.Good →
  f.W.PosSemidef ∧ (cap (f.b^2)-f.W).PosSemidef ∧ f.W.trace ≤ 2 ∧
  (∀ x : Vec, (∀ t : ℝ, f.value x t ≤ q f.W x) ∧ ∃ t : ℝ, f.value x t = q f.W x)

def ResponseBound : Prop := ∀ f : HeadData, f.Good → ∀ h : Vec, norm2 h = 1 →
  trace (response (f.b^2) f.W) ≤ 2+f.loss h

def ResponseForm : Prop := ∀ (a b : ℝ) (W : Three), 0 < b → b ≤ a → a^2+b^2 = 1 →
  W.PosSemidef → (cap (b^2)-W).PosSemidef → ∀ x y : Vec,
    q W ((1-weight (b^2)) *ᵥ x + D a b *ᵥ y) - norm2 y ≤ q (response (b^2) W) x

def ScoreExpansion : Prop := ∀ f : HeadData, f.Good → ∀ E : Three,
  score ((1-f.P)*cross f.dx E) = 1-f.S.trace +
    ∑ i : I, (let y := f.dx *ᵥ unit i - Eᵀ i
              f.value (f.tx *ᵥ unit i + f.dx *ᵥ y) (y 2) - norm2 y + (y 2)^2)

def TailExpansion : Prop := ∀ f : HeadData, f.Good → ∀ h : Vec,
  trace (f.P*(vecMulVec h h ⊗ₖ (1-vecMulVec (unit 2) (unit 2)))) = q f.S h

def NormalHead : Prop := ∀ f : HeadData, f.Good → ∀ (E : Three) (h : Vec), norm2 h = 1 →
  score ((1-f.P)*cross f.dx E) + q f.S h ≤ 3
end
end ATG.Shared
