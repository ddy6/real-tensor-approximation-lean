import ATG.Scalar

/-! Scalar reduction with separate coefficients on the missed plane.
The variables p and q are squared lengths and ρ is a squared cosine. -/
namespace ATG.Angle
noncomputable section

def b (a : ℝ) := 2*a-a^2
def den (a k t : ℝ) := b a*t^2 - k^2*(1-t)
def base (a k t : ℝ) := b a*t+2*(k-a*t)-k^2
def cost (a k t : ℝ) := (k-a*t)^2*(1-t) / den a k t
def test (a k t l : ℝ) := base a k t - cost a k t*l
def target : ℝ := 8493/10000
def good (a k t : ℝ) := 0 < a ∧ a < 1 ∧ a*t ≤ k ∧ 0 < den a k t

structure Data (r p q x y ρ δ L : ℝ) : Prop where
  half : 1/2 ≤ r
  lt : r < 1
  pos : 0 < p
  pos' : 0 < q
  unit : ρ ≤ 1
  xx : x^2 ≤ p
  yy : y^2 ≤ q
  joint : ∀ d e z : ℝ, 0 ≤ d → 0 ≤ e → d ≤ z → e ≤ z →
    d*e*(1-ρ) ≤ (z-d)*(z-e) → d*(x^2/p) + e*(y^2/q) ≤ z
  err : ∀ k l : ℝ, 2*k*(1-x)+2*l*(1-y)-k^2*(1+p)-l^2*(1+q) ≤ δ
  loss : ∀ a c : ℝ, 0 < a → a < 1 → 0 < c → c < 1 →
    ρ*(a+c-a*c)^2 ≤ b a*b c →
    b a*(r+r^2*p/(1-r)) + b c*((1-r)+(1-r)^2*q/r) -
      2*a*r*(1-x)-2*c*(1-r)*(1-y) ≤ L

theorem complete {a t k p : ℝ} (x : ℝ) (ht : t < 1)
    (hd : 0 < den a k t) (hp : 0 < p) :
    test a k t (x^2/p) ≤ 2*k*(1-x)-k^2*(1+p)+b a*(t+t^2*p/(1-t))-2*a*t*(1-x) := by
  have ht' : 0 < 1-t := sub_pos.mpr ht
  have he : (den a k t*p - (k-a*t)*x*(1-t))^2 / (den a k t * p * (1-t)) =
      den a k t*p/(1-t) - 2*(k-a*t)*x + cost a k t*(x^2/p) := by
    unfold cost
    field_simp
    ring
  have hh := div_nonneg (sq_nonneg (den a k t*p - (k-a*t)*x*(1-t)))
    (mul_pos (mul_pos hd hp) ht').le
  have hc : den a k t*p/(1-t) = b a*(t^2*p/(1-t))-k^2*p := by
    unfold den
    field_simp
  rw [he,hc] at hh
  unfold test base
  linarith only [hh]

variable {r p q x y ρ δ L : ℝ}

theorem combine (h : Data r p q x y ρ δ L) {a c k l : ℝ}
    (hx : good a k r) (hy : good c l (1-r))
    (hangle : ρ*(a+c-a*c)^2 ≤ b a*b c) :
    test a k r (x^2/p) + test c l (1-r) (y^2/q) ≤ δ + L := by
  have ha := complete x h.lt hx.2.2.2 h.pos
  have hc := complete y (show 1-r < 1 by linarith only [h.half]) hy.2.2.2 h.pos'
  rw [show 1-(1-r)=r by ring] at hc
  linarith only [ha,hc,h.err k l,h.loss a c hx.1 hx.2.1 hy.1 hy.2.1 hangle]

theorem common (h : Data r p q x y ρ δ L) (a : ℝ) :
    ρ*(a+a-a*a)^2 ≤ b a*b a := by
  have hb : a+a-a*a = b a := by unfold b; ring
  rw [hb,← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) h.unit

end
end ATG.Angle
