import ATG.AngleBox

/-! Rational endpoint checks and their transport to real inequalities. -/
namespace ATG.Angle
noncomputable section

abbrev bQ (a : ℚ) := 2*a-a^2
abbrev denQ (a k t : ℚ) := bQ a*t^2 - k^2*(1-t)
abbrev baseQ (a k t : ℚ) := bQ a*t+2*(k-a*t)-k^2
abbrev costQ (a k t : ℚ) := (k-a*t)^2*(1-t) / denQ a k t
abbrev targetQ : ℚ := 8493/10000
abbrev goodQ (a k t : ℚ) := 0 < a ∧ a < 1 ∧ a*t ≤ k ∧ 0 < denQ a k t

abbrev cutQ (a c : ℚ) := bQ a*bQ c/(a+c-a*c)^2

abbrev lowQ (a c k l r : ℚ) : Prop :=
  goodQ a k r ∧ goodQ c l (1-r) ∧
    targetQ ≤ baseQ a k r + baseQ c l (1-r) - costQ a k r - costQ c l (1-r)

abbrev highQ (a k l r θ : ℚ) : Prop :=
  let z := baseQ a k r + baseQ a l (1-r) - targetQ
  let d := costQ a k r
  let e := costQ a l (1-r)
  goodQ a k r ∧ goodQ a l (1-r) ∧ d ≤ z ∧ e ≤ z ∧ d*e*(1-θ) ≤ (z-d)*(z-e)

abbrev boxQ (l u a c k j z m n : ℚ) : Prop :=
  0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ lowQ a c k j l ∧ lowQ a c k j u ∧
    highQ z m n l (cutQ a c) ∧ highQ z m n u (cutQ a c)


theorem box_cast {l u a c k j z m n : ℚ} (hb : boxQ l u a c k j z m n) :
    box l u a c k j z m n := by
  simp only [boxQ,lowQ,highQ,baseQ,costQ,goodQ,denQ,cutQ,targetQ,bQ] at hb
  simp only [box,low,high,base,cost,good,den,cut,target,b]
  simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at hb
  push_cast at hb
  exact hb

/-- Each entry is independently checked before adjacent intervals are joined. -/
def Covers (l u : ℚ) : Prop :=
  ∀ {r p q x y ρ δ L : ℝ}, Data r p q x y ρ δ L → l ≤ r → r ≤ u → target ≤ δ+L

theorem cover_leaf {l u a c k j z m n : ℚ} (hb : boxQ l u a c k j z m n) :
    Covers l u := fun h hl hu => box_value h (box_cast hb) hl hu

theorem cover_join {l t u : ℚ} (h₁ : Covers l t) (h₂ : Covers t u) : Covers l u := by
  intro r p q x y ρ δ L h hl hu
  rcases le_total r (t:ℝ) with ht|ht
  · exact h₁ h hl ht
  · exact h₂ h ht hu

end
end ATG.Angle
