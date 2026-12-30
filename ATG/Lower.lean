import ATG.LowerSupport
import ATG.Supremum

/-! Finite witnesses for every triangular budget, the marked-pair
approximation for intermediate budgets, and the matching lower bound. -/
namespace ATG
open Matrix Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Lower

theorem twice_triangular (k : ℕ) : 2*(k*(k-1)/2)+k = k*k := by
  rw [Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]
  cases k with
  | zero => rfl
  | succ k => simp [Nat.mul_succ]

theorem twice_triangular_real (k : ℕ) : 2*((k*(k-1)/2 : ℕ):ℝ)+k = (k:ℝ)*k := by
  exact_mod_cast twice_triangular k

/-- Correct the active square and the two marked rectangles. The rank
equals the count of unordered active pairs, including all added pairs. -/
theorem lower_witness {S R T : Finset ι} (hr : R ⊆ S) (ht : Disjoint S T)
    {q : ℝ} (hq : q ≠ 0) :
    let m := S.card*(S.card-1)/2 + R.card*T.card
    ∃ (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ),
      M.rank = m ∧ score (M + cross C E) =
        2*(m:ℝ)+S.card - (S.card:ℝ)*T.card/q^2 := by
  refine ⟨diagonal (cx S R T q), diagonal (exx S R T q),
    corr (support S R T) (weight R T q), ?_, ?_⟩
  · have h := corr_rank S (support S R T) (weight R T q)
      (support_swap S R T) (weight_ne R T hq) (support_diag hr)
    rw [support_size hr ht] at h
    push_cast at h
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add, Nat.cast_mul]
    linarith only [h, twice_triangular_real S.card]
  · rw [corr_plus_cross, score, corr_score _ _ (err_diag hr q), err_energy hr ht hq,
      support_size hr ht, Nat.cast_add, Nat.cast_add]
    push_cast
    linarith only [twice_triangular_real S.card]

end Lower

/-- A finite witness at each triangular budget, including full saturation. -/
theorem triangular_attainment (k : ℕ) (hk : k ≤ Fintype.card ι) :
    let m := k*(k-1)/2
    ∃ (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ),
      M.rank ≤ m ∧ 2*trace (M + cross C E) - energy (M + cross C E) =
        2*(m:ℝ)+k := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (show k ≤ univ.card by simpa using hk)
  obtain ⟨C,E,M,hr,h⟩ := Lower.lower_witness (S := S) (R := ∅) (T := ∅)
    (empty_subset _) (disjoint_empty_right _) (one_ne_zero : (1:ℝ) ≠ 0)
  simp only [hs, card_empty, Nat.cast_zero, mul_zero, add_zero, zero_div, sub_zero] at hr h
  exact ⟨C,E,M,hr.le,h⟩

/-- An exact formula for every nonzero real scale q in the one-extra-index
construction. The remainder r is the number of marked active indices. -/
theorem marked_construction (k r : ℕ) (hk : k < Fintype.card ι) (hr : r ≤ k)
    {q : ℝ} (hq : q ≠ 0) :
    let m := k*(k-1)/2+r
    ∃ (C E : Matrix ι ι ℝ) (M : Matrix (ι × ι) (ι × ι) ℝ),
      M.rank = m ∧ score (M + cross C E) = 2*(m:ℝ)+k - (k:ℝ)/q^2 := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (show k ≤ univ.card by simpa using hk.le)
  obtain ⟨R, hR, hrc⟩ := exists_subset_card_eq (s := S) (show r ≤ S.card by rwa [hs])
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := univ)
    (by simpa [hs] using hk)
  obtain ⟨C,E,M,hm,h⟩ := Lower.lower_witness hR (T := {z}) (by simpa using hz) hq
  simp only [hs, hrc, card_singleton, Nat.cast_one, mul_one] at hm h
  exact ⟨C,E,M,hm,h⟩


/-- Send the excess error below any positive gap by choosing the scale
explicitly. This proves the lower bound for the actual supremum. -/
theorem F_marked_lower (k r : ℕ) (hk : k < Fintype.card ι) (hr : r ≤ k) :
    let m := k*(k-1)/2+r
    2*(m:ℝ)+k ≤ F ι m := by
  let m := k*(k-1)/2+r
  let δ := 2*(m:ℝ)+k - F ι m
  change 2*(m:ℝ)+k ≤ F ι m
  by_contra! h
  have hd : 0 < δ := sub_pos.mpr h
  let q := Real.sqrt ((k:ℝ)/δ+1)
  have hq : 0 < q := by unfold q; positivity
  have he : (k:ℝ)/q^2 < δ := by
    rw [div_lt_iff₀ (sq_pos_of_pos hq), show q^2 = (k:ℝ)/δ+1 from
      Real.sq_sqrt (by positivity), mul_add, mul_div_cancel₀ _ hd.ne']
    linarith
  obtain ⟨C,E,M,hM,hX⟩ := marked_construction k r hk hr hq.ne'
  have hi := score_le_F C E M (m := m) hM.le
  rw [hX] at hi
  change 2*(m:ℝ)+k - (k:ℝ)/q^2 ≤ F ι m at hi
  unfold δ at he
  linarith

/-- The identity is attained once there are enough ordinary terms for
every unordered pair. -/
theorem F_saturation (m : ℕ)
    (hm : Fintype.card ι * (Fintype.card ι - 1) / 2 ≤ m) :
    F ι m = (Fintype.card ι : ℝ)^2 := by
  apply le_antisymm
  · apply F_le
    intro C E M _
    rw [score, ← energy_shift, Fintype.card_prod, Nat.cast_mul, sq]
    exact sub_le_self _ (energy_nonneg _)
  · obtain ⟨C,E,M,hr,hX⟩ := triangular_attainment (Fintype.card ι) (le_refl _)
    have h := score_le_F C E M (hr.trans hm)
    rw [score, hX, Lower.twice_triangular_real, ← sq] at h
    exact h

/-- At triangular budgets above the threshold the upper envelope is
attained by the finite construction. -/
theorem F_triangular (k : ℕ) (hk : k ≤ Fintype.card ι) (hl : 265 ≤ k*(k-1)/2) :
    let m := k*(k-1)/2
    F ι m = 2*(m:ℝ)+k := by
  let m := k*(k-1)/2
  have hnat : 2*m+k = k*k := Lower.twice_triangular k
  have hm : m ≤ Fintype.card (ι × ι) := by
    rw [Fintype.card_prod]
    exact le_trans (show m ≤ k*k by omega) (Nat.mul_le_mul hk hk)
  have hk1 : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0] at hl
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have he : 1+8*(m:ℝ) = (2*(k:ℝ)-1)^2 := by
    have h₁ : 2*(m:ℝ)+k = (k:ℝ)*k := Lower.twice_triangular_real k
    linarith only [h₁]
  change F ι m = 2*(m:ℝ)+k
  apply le_antisymm
  · have h := F_sharp hm hl
    rw [he, Real.sqrt_sq (by linarith)] at h
    linarith only [h]
  · obtain ⟨C,E,M,hr,hX⟩ := triangular_attainment k hk
    rw [← hX]
    exact score_le_F C E M hr


/-- The lower bound in the same square-root parametrization as the upper
envelope. The arithmetic proof identifies the entire remainder range. -/
theorem F_floor_lower (m : ℕ)
    (hm : m < Fintype.card ι * (Fintype.card ι - 1) / 2) :
    2*(m:ℝ) + (⌊(1 + Real.sqrt (1+8*(m:ℝ)))/2⌋₊ : ℝ) ≤ F ι m := by
  let ρ := (1 + Real.sqrt (1+8*(m:ℝ)))/2
  let k := ⌊ρ⌋₊
  let t := k*(k-1)/2
  have hs := Real.sq_sqrt (show 0 ≤ 1+8*(m:ℝ) by positivity)
  have hρ : 1 ≤ ρ := by
    unfold ρ
    nlinarith only [hs, Real.sqrt_nonneg (1+8*(m:ℝ)), Nat.cast_nonneg (α := ℝ) m]
  have hρ' : ρ * (ρ-1) = 2*(m:ℝ) := by unfold ρ; linarith only [hs]
  have hk : (k:ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hk' : ρ < (k:ℝ) + 1 := Nat.lt_floor_add_one ρ
  have ht : 2*(t:ℝ)+k = (k:ℝ)*k := Lower.twice_triangular_real k
  have h₁ : t ≤ m := by
    have h : (t:ℝ) ≤ m := by
      linarith only [hρ', ht, mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ ρ+k-1 by linarith [Nat.cast_nonneg (α := ℝ) k])]
    exact_mod_cast h
  have h₂ : m < t+k := by
    have h : (m:ℝ) < (t:ℝ)+k := by
      linarith only [hρ', ht, mul_pos (sub_pos.mpr hk')
        (show 0 < ρ+k by linarith [Nat.cast_nonneg (α := ℝ) k])]
    exact_mod_cast h
  have h₃ : k < Fintype.card ι := by
    by_contra! h
    have h₄ : Fintype.card ι * (Fintype.card ι - 1) / 2 ≤ t :=
      Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
    omega
  have h := F_marked_lower k (m-t) h₃ (by omega)
  change 2*((t+(m-t):ℕ):ℝ)+k ≤ F ι (t+(m-t)) at h
  rw [Nat.add_sub_of_le h₁] at h
  exact h

end
end ATG
