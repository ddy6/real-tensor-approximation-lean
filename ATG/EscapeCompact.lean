import ATG.EscapeMatrix
import Mathlib.Topology.Instances.Matrix

/-! Compact sets of admissible pairs above a strictly positive gap.
We encode rank by an auxiliary idempotent of trace two and normalize
the crossed factors. This avoids a closure assumption for the two ranks. -/
namespace ATG.Escape
open Matrix Finset SmallCoordinates
noncomputable section

def ball (ι : Type*) [Fintype ι] (r : ℝ) := {X : Matrix ι ι ℝ | energy X ≤ r}

theorem entry_sq_le {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (i j : ι) :
    (X i j)^2 ≤ energy X := by
  rw [energy_entries]
  exact (single_le_sum (f := fun k => (X i k)^2) (fun _ _ => sq_nonneg _)
    (mem_univ j)).trans (single_le_sum (f := fun p => ∑ q, (X p q)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem ball_compact (ι : Type*) [Fintype ι] (r : ℝ) : IsCompact (ball ι r) := by
  have hc : Continuous (energy : Matrix ι ι ℝ → ℝ) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace
  have ha : IsCompact ((Set.Icc (-r-1) (r+1)).matrix : Set (Matrix ι ι ℝ)) :=
    isCompact_Icc.matrix
  apply ha.of_isClosed_subset (isClosed_le hc continuous_const)
  intro X hX
  apply Set.mem_matrix.mpr
  intro i j
  have hh := (entry_sq_le X i j).trans (show energy X ≤ r from hX)
  exact ⟨by nlinarith only [hh, sq_nonneg (X i j + 1), sq_nonneg (X i j)],
    by nlinarith only [hh, sq_nonneg (X i j - 1), sq_nonneg (X i j)]⟩

theorem crossed_energy (C E : Mat) : energy (cross C E) = energy C * energy E := by
  simp only [energy_entries, Fintype.sum_prod_type, cross, of_apply, mul_pow]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_mul]

theorem normalize (C E : Mat) {B : ℝ} (hB : energy (cross C E) ≤ B) :
    ∃ A D : Mat, energy A ≤ 1 ∧ energy D ≤ B ∧ cross A D = cross C E := by
  rcases (energy_nonneg C).eq_or_lt with hz | hp
  · have hC : C = 0 := by
      ext i j
      rw [zero_apply]
      nlinarith only [entry_sq_le C i j, hz]
    subst C
    refine ⟨0,0,by simp [energy],?_,?_⟩
    · simpa [energy] using (energy_nonneg (cross 0 E)).trans hB
    · ext a b
      simp [cross]
  let s := Real.sqrt (energy C)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hsq : s^2 = energy C := Real.sq_sqrt hp.le
  refine ⟨s⁻¹ • C,s • E,?_,?_,?_⟩
  · rw [energy_smul, inv_pow, ← hsq, inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · rw [energy_smul, hsq, ← crossed_energy]
    exact hB
  · ext a b
    simp only [cross, of_apply, smul_apply, smul_eq_mul]
    field_simp

theorem ordinary_bound (M Y : Big) {B : ℝ} (hY : energy Y ≤ B)
    (hs : 6 ≤ score (M+Y)) : energy M ≤ 72+2*B := by
  have h1 : energy (1:Big) = 9 := by
    rw [energy, transpose_one, Matrix.one_mul, trace_one]
    norm_num [I,Grid]
  rw [score, ← energy_shift] at hs
  norm_num [I,Grid] at hs
  have h₂ := energy_add_le (1:Big) (-(1-(M+Y)))
  rw [energy_neg, ← sub_eq_add_neg, sub_sub_cancel] at h₂
  have h₃ := energy_add_le (M+Y) (-Y)
  rw [energy_neg, ← sub_eq_add_neg, add_sub_cancel_right] at h₃
  linarith

theorem rank_of_projected {P M : Big} (hP : P*P = P) (hM : P*M = M) (ht : trace P = 2) :
    M.rank ≤ 2 := by
  let b := Pi.basisFun ℝ Grid
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin b b P)) (Matrix.toLin b b P) := by
    rw [LinearMap.isProj_range_iff_isIdempotentElem]
    exact (Matrix.toLin_mul b b b P P).symm.trans (congrArg (Matrix.toLin b b) hP)
  have h : P.trace = (P.rank : ℝ) := by
    rw [← Matrix.trace_toLin_eq P b, P.rank_eq_finrank_range_toLin b b]
    exact hp.trace
  have hr : P.rank = 2 := by exact_mod_cast h.symm.trans ht
  calc
    _ = (P*M).rank := by rw [hM]
    _ ≤ P.rank := rank_mul_le_left _ _
    _ = _ := hr

end
end ATG.Escape
