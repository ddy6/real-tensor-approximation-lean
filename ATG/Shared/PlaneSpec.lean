import ATG.Shared.ScalarSpec

/-! The compressed pair of four-dimensional forms.
Rows of the two-plane are ordered x, p, y, z, t, r, d, o. -/
namespace ATG.Shared
noncomputable section

abbrev Row := Fin 8 → ℝ

structure Data where
  a : ℝ
  b : ℝ
  v : ℝ
  u : ℝ
  m : ℝ
  n : ℝ
  H : ℝ
  A : ℝ
  B : ℝ

namespace Data
variable (f : Data)

def Good : Prop := 0 < f.b ∧ f.b ≤ f.a ∧ f.a^2+f.b^2 = 1 ∧ f.H^2+f.A^2+f.B^2 = 1
def V := f.v^2+f.u^2
def M := f.m^2+f.n^2
def W := 1+f.V+f.a^2*f.M
def T := 1+f.b^2*(f.V+f.M)
def C := 2+(1+f.b^2)*f.V+f.M

def out1 (c x i d : ℝ) := f.v*x+i+c*f.m*d
def out2 (c x j d : ℝ) := f.u*x+j+c*f.n*d
def block (c x i j d : ℝ) :=
  (f.out1 c x i d)^2+(f.out2 c x j d)^2+
    (f.H*x+f.A*i+f.B*j)^2-(x^2+i^2+j^2)
def qual (X : Row) :=
  f.block f.a (X 0) (f.a*X 1) (X 3) (X 5) + f.block f.b (f.b*X 1) (X 2) (X 4) (X 6)

def kill (g h : ℝ) (X : Row) :=
  g*f.out1 f.a (X 0) (f.a*X 1) (X 5) + h*f.out2 f.a (X 0) (X 3) (X 5)

def Upper (r : ℝ) : Prop := ∀ x i j d : ℝ, f.block f.a x i j d ≤ r*(x^2+i^2+j^2+d^2)
def Defect (r g h : ℝ) : Prop :=
  let x := g*f.v+h*f.u
  let z := -h*f.v+g*f.u
  let w := f.a*(-h*f.m+g*f.n)
  let A := g*f.A+h*f.B
  let B := -h*f.A+g*f.B
  z^2+w^2+((f.H-x*A)^2+(1+x^2)*B^2)/(r+1) ≤ f.W-r
end Data

def size (X : Row) := (X 0)^2+(X 1)^2+(X 2)^2+(X 3)^2+(X 4)^2+(X 5)^2+(X 6)^2+(X 7)^2
def IsPair (X Y : Row) : Prop := ∀ c d : ℝ, size (fun i => c*X i+d*Y i) = c^2+d^2

def TopBound : Prop := ∀ f : Data, f.Good →
  ∃ r : ℝ, 0 ≤ r ∧ f.Upper r ∧
    (f.C < 2*r → ∃ g h : ℝ, g^2+h^2 = 1 ∧ f.Defect r g h)

def AllRows : Prop := ∀ (f : Data) (r : ℝ), f.Good → 0 ≤ r → f.Upper r →
  ∀ X : Row, f.qual X ≤ r*size X

def OtherRow : Prop := ∀ (f : Data) (r g h : ℝ), f.Good → f.C < 2*r →
  g^2+h^2 = 1 → f.Defect r g h →
  ∀ X : Row, f.kill g h X = 0 → f.qual X ≤ (f.C-r)*size X

def PlaneBound : Prop := ∀ (f : Data) (X Y : Row), f.Good → IsPair X Y → f.qual X+f.qual Y ≤ f.C
end
end ATG.Shared
