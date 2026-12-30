import ATG.Shared.PlaneSpec

namespace ATG.Shared
noncomputable section
def Data.price (f : Data) (r : ℝ) :=
  min (f.C-r) ((f.C-r)*(f.W-r)/(f.a^2*(f.b^2*f.V+(f.W-r))))

def FirstRow : Prop := ∀ (f : Data) (r g h : ℝ), f.Good → f.C < 2*r →
  g^2+h^2 = 1 → f.Defect r g h →
  ∀ X : Row, f.kill g h X = 0 →
    f.block f.a (X 0) (f.a*X 1) (X 3) (X 5) ≤
      (f.C-r)*((X 0)^2+(X 5)^2) + f.price r*((f.a*X 1)^2+(X 3)^2)

def SecondRow : Prop := ∀ (f : Data) (r : ℝ), f.Good → r ≤ f.W →
  ∀ p i j d : ℝ, f.block f.b (f.b*p) i j d ≤
    (f.C-r)*(i^2+j^2+d^2) + ((f.C-r)-f.a^2*f.price r)*p^2
end
end ATG.Shared
