import ATG.Coordinates
import ATG.Energy

/-! Ordinary corrections supported on a symmetric set of ordered pairs.
The correction divided by two is idempotent. Its trace determines the rank. -/

namespace ATG.Lower
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_twice_projection (M : Matrix ι ι ℝ) (hm : M*M = (2:ℝ) • M) :
    2 * (M.rank : ℝ) = M.trace := by
  let P := (1/2:ℝ) • M
  have hP : P * P = P := by
    unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, hm, smul_smul, smul_smul]
    norm_num
  have hMP : M * P = M := by
    unfold P
    rw [Matrix.mul_smul, hm, smul_smul]
    norm_num
  have hmr : M.rank ≤ P.rank := hMP ▸ (Matrix.rank_mul_le_right M P)
  have hpr : P.rank ≤ M.rank := by
    calc
      _ = (P * P).rank := by rw [hP]
      _ = (((1/2:ℝ) • P) * M).rank := by
        exact congrArg Matrix.rank ((Matrix.mul_smul P (1/2:ℝ) M).trans
          (Matrix.smul_mul (1/2:ℝ) P M).symm)
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  let b := Pi.basisFun ℝ ι
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin b b P)) (Matrix.toLin b b P) := by
    rw [LinearMap.isProj_range_iff_isIdempotentElem]
    exact (Matrix.toLin_mul b b b P P).symm.trans (congrArg (Matrix.toLin b b) hP)
  have ht : P.trace = (P.rank : ℝ) := by
    rw [← Matrix.trace_toLin_eq P b, P.rank_eq_finrank_range_toLin b b]
    exact hp.trace
  rw [le_antisymm hmr hpr, ← ht]
  unfold P
  rw [trace_smul, smul_eq_mul]; ring

omit [Fintype ι] in
theorem diag_cross (c e : ι → ℝ) (a b : ι × ι) :
    cross (diagonal c) (diagonal e) a b =
      if a.swap = b then c a.1 * e a.2 else 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  simp only [cross, of_apply, diagonal_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hl : i = l <;> by_cases hk : j = k <;> simp [hl, hk]

def twist (v : ι × ι → ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun a b => if a.swap = b then v a else 0

def mask (A : Finset (ι × ι)) (a : ι × ι) : ℝ := if a ∈ A then 1 else 0

def rate (A : Finset (ι × ι)) (w : ι → ℝ) (a : ι × ι) : ℝ :=
  if a ∈ A then w a.1 / w a.2 else 0

def corr (A : Finset (ι × ι)) (w : ι → ℝ) := diagonal (mask A) - twist (rate A w)

theorem corr_sq (A : Finset (ι × ι)) (w : ι → ℝ)
    (ha : ∀ a, a.swap ∈ A ↔ a ∈ A) (hw : ∀ i, w i ≠ 0) :
    corr A w * corr A w = (2:ℝ) • corr A w := by
  let D := diagonal (mask A)
  let W := twist (rate A w)
  have hD : D * D = D := by
    ext a b
    rw [show D = diagonal (mask A) from rfl, diagonal_mul, diagonal_apply]
    by_cases h : a ∈ A <;> simp [mask, h]
  have hDW : D * W = W := by
    ext a b
    rw [show D = diagonal (mask A) from rfl, diagonal_mul]
    by_cases h : a ∈ A <;> simp [mask, W, twist, rate, h]
  have hWD : W * D = W := by
    ext a b
    rw [show D = diagonal (mask A) from rfl, mul_diagonal]
    by_cases hab : a.swap = b
    · subst b
      by_cases h : a ∈ A <;> simp [mask, W, twist, rate, ha, h]
    · simp [W, twist, hab]
  have hW : W * W = D := by
    ext a b
    rw [Matrix.mul_apply, sum_eq_single a.swap]
    · by_cases h : a ∈ A <;> by_cases hab : a = b <;>
        simp [D, W, twist, rate, mask, ha, h, hab, hw]
    · intro d _ hd
      simp [W, twist, Ne.symm hd]
    · simp
  change (D-W)*(D-W) = (2:ℝ) • (D-W)
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hD, hDW, hWD, hW]
  ext a b
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring



theorem trace_twist (v : ι × ι → ℝ) :
    (twist v).trace = ∑ i, v (i,i) := by
  rw [trace, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp [twist]
  · intro j _ hj
    simp [twist, hj]
  · simp

theorem energy_twist (v : ι × ι → ℝ) :
    energy (twist v) = ∑ a, (v a)^2 := by
  rw [energy_entries]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single a.swap]
  · simp [twist]
  · intro b _ h
    simp [twist, Ne.symm h]
  · simp

theorem mask_trace (A : Finset (ι × ι)) : (diagonal (mask A)).trace = A.card := by
  rw [trace_diagonal]
  simp [mask]

theorem corr_rank (S : Finset ι) (A : Finset (ι × ι)) (w : ι → ℝ)
    (ha : ∀ a, a.swap ∈ A ↔ a ∈ A) (hw : ∀ i, w i ≠ 0)
    (hdiag : ∀ i, (i,i) ∈ A ↔ i ∈ S) :
    2 * ((corr A w).rank : ℝ) = (A.card : ℝ) - S.card := by
  rw [rank_twice_projection _ (corr_sq A w ha hw), corr, trace_sub,
    mask_trace, trace_twist]
  simp [rate, hdiag, hw]

theorem corr_score (A : Finset (ι × ι)) (v : ι × ι → ℝ) (hv : ∀ i, v (i,i) = 0) :
    2 * (diagonal (mask A) + twist v).trace - energy (diagonal (mask A) + twist v) =
      (A.card : ℝ) - ∑ a, (v a)^2 := by
  have hd : energy (diagonal (mask A)) = (A.card : ℝ) := by
    rw [energy, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
    simp [mask]
  have ht : trace ((diagonal (mask A))ᵀ * twist v) = 0 := by
    rw [diagonal_transpose, trace, Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases h : i = j <;> simp [twist, h, hv]
  rw [trace_add, mask_trace, trace_twist, energy_add, hd, ht, energy_twist]
  simp only [hv, sum_const_zero]
  ring

end
end ATG.Lower
