import ATG.Shared.Tail
import ATG.ThreeLower

/-! A sufficient head inequality for the unrestricted score.
The splitting direction may depend on the projection and on both factors. -/
namespace ATG.Head
open Matrix Compression
open scoped Kronecker
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The projected score for the retained columns plus the tail allowance
that depends on the direction of the removed column. -/
def test (P : Matrix (ι × ι) (ι × ι) ℝ) (C E : Matrix ι ι ℝ) (r h : ι → ℝ) : ℝ :=
  score ((1-P) * cross (C * (1 - vecMulVec r r)) E) +
    trace (P * (vecMulVec h h ⊗ₖ (1 - vecMulVec r r)))

/-- An estimate for every admissible ordinary summand. -/
theorem score_le_of_test {m : ℕ} {P M : Matrix (ι × ι) (ι × ι) ℝ}
    (hp : Projector P m) (hf : P * M = M) (C E : Matrix ι ι ℝ)
    {r : ι → ℝ} (hr : r ⬝ᵥ r = 1) {b : ℝ}
    (hbound : ∀ h : ι → ℝ, h ⬝ᵥ h = 1 → test P C E r h ≤ b) :
    score (M + cross C E) ≤ (m : ℝ) + 1 + b := by
  obtain ⟨h, hh, ht⟩ := Tail.split_cross_le hp.1 hp.2.1 hr C E
  have hu := hbound h hh
  unfold test at hu
  linarith only [dominated hp hf (cross C E), ht, hu]

/-- It suffices to find one good direction for each triple P, C, E.
This theorem does not assert that such a direction always exists. -/
theorem F_three_eq_of_test
    (H : ∀ (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
      (C E : Matrix (Fin 3) (Fin 3) ℝ), Projector P 2 →
      ∃ r : Fin 3 → ℝ, r ⬝ᵥ r = 1 ∧ ∀ h : Fin 3 → ℝ, h ⬝ᵥ h = 1 →
        test P C E r h ≤ 3) :
    F (Fin 3) 2 = 6 := by
  refine le_antisymm (F_le ?_) small_lower
  intro C E M hr
  obtain ⟨P, ps, pp, hf, ht⟩ := exists_complement M 2 hr (by decide)
  have hp : Projector P 2 := ⟨ps, pp, ht⟩
  obtain ⟨r, hu, hb⟩ := H P C E hp
  have hs := score_le_of_test hp hf C E hu hb
  norm_num at hs
  exact hs

/-- A strict improvement forces a single triple defeating every split,
with an adverse unit direction possibly depending on that split. -/
theorem exists_bad_test (hF : 6 < F (Fin 3) 2) :
    ∃ (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
      (C E : Matrix (Fin 3) (Fin 3) ℝ), Projector P 2 ∧
      ∀ r : Fin 3 → ℝ, r ⬝ᵥ r = 1 → ∃ h : Fin 3 → ℝ, h ⬝ᵥ h = 1 ∧
        3 < test P C E r h := by
  by_contra! h
  exact (ne_of_gt hF) (F_three_eq_of_test h)

end
end ATG.Head
