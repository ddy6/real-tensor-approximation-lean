import ATG.Lower
import ATG.Small

/-! Equivalence to the nonzero trace-ratio problem and an explicit uniform remainder. -/
namespace ATG
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem energy_positive {X : Matrix ι ι ℝ} (hn : X ≠ 0) : 0 < energy X := by
  refine lt_of_le_of_ne (energy_nonneg X) ?_
  intro hz
  apply hn
  rw [energy_entries] at hz
  ext i j
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
      (fun j _ => sq_nonneg (X i j)))).mp hz.symm i (mem_univ _)
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (X i j))).mp h j (mem_univ _)
  exact sq_eq_zero_iff.mp he

def ratios (ι : Type*) [Fintype ι] (m : ℕ) : Set ℝ :=
  {s | ∃ (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ),
    M.rank ≤ m ∧ M+cross C E ≠ 0 ∧ s = trace (M+cross C E)^2 / energy (M+cross C E)}

variable [DecidableEq ι]

theorem ratio_equivalence [Nonempty ι] (m : ℕ) : F ι m = sSup (ratios ι m) := by
  have hu : ∀ r ∈ ratios ι m, r ≤ F ι m := by
    rintro _ ⟨C,E,M,hr,hx,rfl⟩
    exact ratio_le_F C E M hr (energy_positive hx)
  have hb : BddAbove (ratios ι m) := ⟨F ι m,hu⟩
  let X := (0 : Matrix (ι × ι) (ι × ι) ℝ) + cross (1 : Matrix ι ι ℝ) 1
  have hn : X ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    have he := congrArg (fun Y : Matrix (ι × ι) (ι × ι) ℝ => Y (i,i) (i,i)) h
    simp [X,cross] at he
  have hh : trace X^2 / energy X ∈ ratios ι m := ⟨1,1,0,by simp,hn,rfl⟩
  apply le_antisymm _ (csSup_le ⟨_,hh⟩ hu)
  apply F_le
  intro C E M hr
  by_cases hx : M+cross C E = 0
  · rw [hx,score,energy]
    simp only [trace_zero,transpose_zero,mul_zero,sub_zero]
    exact le_trans (div_nonneg (sq_nonneg _) (energy_nonneg X)) (le_csSup hb hh)
  · have he := energy_positive hx
    refine le_trans ?_ (le_csSup hb (show trace (M+cross C E)^2/energy (M+cross C E) ∈
      ratios ι m from ⟨C,E,M,hr,hx,rfl⟩))
    rw [le_div_iff₀ he,score]
    linarith only [sq_nonneg (trace (M+cross C E)-energy (M+cross C E))]

/-- Explicit, uniform version of the sharp second term below saturation. -/
theorem uniform_remainder (m : ℕ)
    (hm : m < Fintype.card ι * (Fintype.card ι - 1) / 2) :
    -(1/2:ℝ) < F ι m - (2*(m:ℝ)+Real.sqrt (2*m)) ∧
    F ι m - (2*(m:ℝ)+Real.sqrt (2*m)) ≤ 25/2 := by
  have hc : m ≤ Fintype.card (ι × ι) := by
    rw [Fintype.card_prod]
    exact (show m ≤ Fintype.card ι * (Fintype.card ι - 1) by omega).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  constructor
  · have hlo := F_floor_lower m hm
    have hf := Nat.lt_floor_add_one ((1+Real.sqrt (1+8*(m:ℝ)))/2)
    have hs : 2*Real.sqrt (2*m) ≤ Real.sqrt (1+8*(m:ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2*m by positivity)]
    linarith only [hlo,hf,hs]
  · have hi := F_envelope hc
    unfold envelope at hi
    dsimp only at hi
    have hs : Real.sqrt (2*(m:ℝ)+1/4) ≤ Real.sqrt (2*m)+1/2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2*m by positivity), Real.sqrt_nonneg (2*(m:ℝ))]
    have hd : max (23-Real.sqrt (2*(m:ℝ)+1/4)) 0 ≤ 23 :=
      max_le (sub_le_self _ (Real.sqrt_nonneg _)) (by norm_num)
    linarith only [hi,hs,pow_le_pow_left₀ (le_max_right _ _) hd 2]

end
end ATG
