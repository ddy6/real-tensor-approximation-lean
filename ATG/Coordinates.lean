import ATG.Projection
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-! Independent singular frames for the two crossed factors. -/

namespace ATG
open Matrix Finset
open scoped Kronecker
noncomputable section

variable {ι : Type*}

/-- The crossed channel has row indices (i,j), column indices (k,l)
and coefficient C(i,l) E(j,k). -/
def cross (C E : Matrix ι ι ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun a b => C a.1 b.2 * E a.2 b.1

theorem cross_transpose (C E : Matrix ι ι ℝ) :
    (cross C E)ᵀ = cross Eᵀ Cᵀ := by
  ext a b
  exact mul_comm _ _

variable [Fintype ι]

theorem cross_mul_cross (C E W V : Matrix ι ι ℝ) :
    cross C E * cross W V = (C * V) ⊗ₖ (E * W) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [cross, kronecker_apply, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  ring

theorem kronecker_mul_cross (A B C E : Matrix ι ι ℝ) :
    (A ⊗ₖ B) * cross C E = cross (A * C) (B * E) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [cross, kroneckerMap_apply, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  ring

variable [DecidableEq ι]

/-- The right singular basis has its two tensor legs exchanged. This yields
the rectangle identity for diagonal overlaps even when the factors have
unrelated singular vectors. The ordinary range is projected in left
singular coordinates. -/
theorem coordinates (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (m : ℕ) (hr : M.rank ≤ m) (hm : m ≤ Fintype.card (ι × ι))
    (hC : ∃ (U V : Matrix ι ι ℝ) (c : ι → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i, 0 ≤ c i) ∧ C * V = U * Matrix.diagonal c)
    (hE : ∃ (Z W : Matrix ι ι ℝ) (e : ι → ℝ),
      Zᵀ * Z = 1 ∧ Z * Zᵀ = 1 ∧ Wᵀ * W = 1 ∧ W * Wᵀ = 1 ∧
      (∀ i, 0 ≤ e i) ∧ E * W = Z * Matrix.diagonal e) :
    ∃ L R P : Matrix (ι × ι) (ι × ι) ℝ, ∃ t : ι × ι → ℝ,
      Lᵀ*L=1 ∧ L*Lᵀ=1 ∧ Rᵀ*R=1 ∧ R*Rᵀ=1 ∧ Lᵀ*cross C E*R=diagonal t ∧
      (∀ a, 0 ≤ t a) ∧ (∀ a b, t a*t b=t (a.1,b.2)*t (b.1,a.2)) ∧
      (∀ a b, (Lᵀ*R) a a*(Lᵀ*R) b b =
        (Lᵀ*R) (a.1,b.2) (b.1,a.2)*(Lᵀ*R) (b.1,a.2) (a.1,b.2)) ∧
      Pᵀ=P ∧ P*P=P ∧ P*(Lᵀ*M*R)=Lᵀ*M*R ∧ P.trace=(m:ℝ) := by
  obtain ⟨U,V,c,hU,hU',hV,hV',hc,hCV⟩ := hC
  obtain ⟨Z,W,e,hZ,hZ',hW,hW',he,hEW⟩ := hE
  let L := U ⊗ₖ Z
  let R := cross W V
  let t (a : ι × ι) := c a.1 * e a.2
  have hLt : Lᵀ = Uᵀ ⊗ₖ Zᵀ := rfl
  have hL : Lᵀ * L = 1 := by
    rw [hLt]
    unfold L
    rw [← mul_kronecker_mul, hU, hZ, one_kronecker_one]
  have hM : (Lᵀ*M*R).rank ≤ m :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)
  obtain ⟨P,hPt,hPP,hPM,htr⟩ := exists_complement (Lᵀ*M*R) m hM hm
  refine ⟨L,R,P,t,hL,?_,?_,?_,?_,fun a => mul_nonneg (hc _) (he _),?_,?_,hPt,hPP,hPM,htr⟩
  · rw [hLt]
    unfold L
    rw [← mul_kronecker_mul, hU', hZ', one_kronecker_one]
  · unfold R
    rw [cross_transpose, cross_mul_cross, hV, hW, one_kronecker_one]
  · unfold R
    rw [cross_transpose, cross_mul_cross, hW', hV', one_kronecker_one]
  · rw [Matrix.mul_assoc]
    unfold R
    rw [cross_mul_cross, hCV, hEW, mul_kronecker_mul,
      diagonal_kronecker_diagonal, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  · intro a b
    dsimp [t]
    ring
  · intro a b
    rw [hLt]
    unfold R
    rw [kronecker_mul_cross]
    simp only [cross, of_apply]
    ring

end
end ATG
