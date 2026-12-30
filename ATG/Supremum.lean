import ATG.MatrixBound
import ATG.LogFree

/-! From the approximation score to the supremum and trace ratios. -/
namespace ATG
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scores with at most m ordinary terms and one crossed term. -/
def scores (ι : Type*) [Fintype ι] (m : ℕ) : Set ℝ :=
  {s | ∃ (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ),
    M.rank ≤ m ∧ s = score (M + cross C E)}

/-- The one-crossed-channel case of F. The index type specifies the side length. -/
def F (ι : Type*) [Fintype ι] (m : ℕ) : ℝ := sSup (scores ι m)

theorem scores_bdd (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    BddAbove (scores ι m) := by
  refine ⟨(Fintype.card (ι × ι) : ℝ), ?_⟩
  rintro _ ⟨C,E,M,_,rfl⟩
  rw [score, ← energy_shift]
  exact sub_le_self _ (energy_nonneg _)

theorem score_le_F (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    {m : ℕ} (hr : M.rank ≤ m) : score (M+cross C E) ≤ F ι m :=
  le_csSup (scores_bdd ι m) ⟨C,E,M,hr,rfl⟩

omit [DecidableEq ι] in
theorem F_le {m : ℕ} {b : ℝ} (h : ∀ (C E : Matrix ι ι ℝ)
    (M : Matrix (ι × ι) (ι × ι) ℝ), M.rank ≤ m → score (M+cross C E) ≤ b) :
    F ι m ≤ b := by
  have hz : (0 : Matrix (ι × ι) (ι × ι) ℝ).rank ≤ m := by simp
  refine csSup_le (s := scores ι m) ⟨_,0,0,0,hz,rfl⟩ ?_
  rintro _ ⟨C,E,M,hr,rfl⟩
  exact h C E M hr

theorem F_envelope {m : ℕ} (hm : m ≤ Fintype.card (ι × ι)) :
    F ι m ≤ envelope m := F_le (fun C E M hr => matrix_envelope C E M m hr hm)

theorem F_sharp {m : ℕ} (hm : m ≤ Fintype.card (ι × ι)) (hlarge : 265 ≤ m) :
    F ι m ≤ 2*(m:ℝ) + (1+Real.sqrt (1+8*(m:ℝ)))/2 :=
  F_le (fun C E M hr => matrix_sharp C E M m hr hm hlarge)

theorem F_log_free {m : ℕ} (hm : m ≤ Fintype.card (ι × ι)) (hm0 : 0 < m) :
    F ι m ≤ 2*(m:ℝ) + 2*Real.sqrt m + 1 :=
  F_le (fun C E M hr => matrix_log_free C E M m hr hm hm0)

omit [DecidableEq ι] in
theorem energy_smul (s : ℝ) (X : Matrix ι ι ℝ) :
    energy (s • X) = s^2 * energy X := by
  simp only [energy_entries, smul_apply, smul_eq_mul, mul_pow, mul_sum]

theorem ratio_le_F (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    {m : ℕ} (hr : M.rank ≤ m) (hx : 0 < energy (M+cross C E)) :
    (trace (M+cross C E))^2 / energy (M+cross C E) ≤ F ι m := by
  let X := M+cross C E
  let a := trace X / energy X
  have hr' : (a • M).rank ≤ m := by
    rw [show a • M = (a • (1 : Matrix (ι × ι) (ι × ι) ℝ))*M by
      rw [Matrix.smul_mul,Matrix.one_mul]]
    exact (rank_mul_le_right _ _).trans hr
  have h := score_le_F (a • C) E (a • M) hr'
  have hcross : cross (a • C) E = a • cross C E := by
    ext i j
    simp [cross, mul_assoc]
  rw [hcross, ← smul_add,score,trace_smul,smul_eq_mul,energy_smul] at h
  refine le_trans (le_of_eq ?_) h
  change 0 < energy X at hx
  change (trace X)^2/energy X = 2*(a*trace X)-a^2*energy X
  unfold a
  field_simp
  ring

end
end ATG
