import ATG.Shared.HeadColumn

/-! Interfaces for the real scalar inequalities. -/
namespace ATG.Shared
noncomputable section

def PolyBounds : Prop := ∀ (l V M e X : ℝ), 0 < l → l ≤ 1/2 → 0 < V → 0 ≤ M →
    0 < e → e*(1+V+M) ≤ (1-l)*V → V-e ≤ X →
    let k := 1-l
    let T := 1+l*(V+M)
    let s := T+e
    let p := k*(l*V+e)/s
    let R := s*e/(k*(l*V+e))
    let t := T-p
    let Q := p*(2+V+k*M-e)
    Q ≤ (1+X)*t ∧ (1 ≤ R → Q ≤ 1+X) ∧ (R ≤ 1 → 0 ≤ t*X+(1+t-R)*(R-Q))

def AngleBound : Prop := ∀ (x H A B t Q R Y : ℝ),
    H^2+A^2+B^2 = 1 → 0 < t → 0 < Q → 0 ≤ Y → Y ≤ R →
    Y*Q = (H-x*A)^2+(1+x^2)*B^2 →
    Q ≤ (1+x^2)*t → (1 ≤ R → Q ≤ 1+x^2) → (R ≤ 1 → 0 ≤ t*x^2+(1+t-R)*(R-Q)) →
    B^2 ≤ Y*(R+(t-R)/(1+t)*H^2)

def RayBound : Prop := ∀ (l V M e x z w H A B : ℝ),
    0 < l → l ≤ 1/2 → 0 < V → 0 ≤ M → 0 < e → e ≤ (1-l)*V →
    x^2+z^2 = V → H^2+A^2+B^2 = 1 →
    let k := 1-l
    let r := 1+V+k*M-e
    let s := 1+l*(V+M)+e
    let R := s*e/(k*(l*V+e))
    let a := (1+R)/(1+s)
    let b := (1+R)/s
    z^2+w^2+((H-x*A)^2+(1+x^2)*B^2)/(r+1) ≤ e →
    a*z^2+b*w^2+(a*H*z+B)^2/(R+(1-a)*H^2) ≤ R

def RayForm : Prop := ∀ (s R z w H A B : ℝ),
    0 < R → R ≤ s → H^2+A^2+B^2 = 1 →
    let a := (1+R)/(1+s)
    let b := (1+R)/s
    a*z^2+b*w^2+(a*H*z+B)^2/(R+(1-a)*H^2) ≤ R →
    ∀ u i j d : ℝ, (z*u+j+w*d)^2 ≤
      s*(u^2+d^2)+R*(i^2+j^2)+u^2+i^2+j^2-(H*u+A*i+B*j)^2

def DefectBound : Prop := ∀ (r x y H A B u i j d : ℝ),
    0 < r → H^2+A^2+B^2 = 1 → 0 < u^2+i^2+j^2+d^2 →
    r*(u^2+i^2+j^2+d^2)+u^2+i^2+j^2-(H*u+A*i+B*j)^2 ≤ (x*u+i+y*d)^2 →
    ((H-x*A)^2+(1+x^2)*B^2)/(r+1) ≤ 1+x^2+y^2-r

end
end ATG.Shared
