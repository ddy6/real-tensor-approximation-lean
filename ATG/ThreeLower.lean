import ATG.Supremum
import ATG.Witness

/-! Conversion of the explicit witnesses to the rank formulation. -/
namespace ATG
open Matrix Finset
noncomputable section

def outerTwo {ι : Type*} (a b d g : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => a i * b j + d i * g j

theorem outerTwo_rank {ι : Type*} [Fintype ι] (a b d g : ι → ℝ) :
    (outerTwo a b d g).rank ≤ 2 := by
  let L : Matrix ι (Fin 2) ℝ := Matrix.of fun i j => if j = 0 then a i else d i
  let R : Matrix (Fin 2) ι ℝ := Matrix.of fun i j => if i = 0 then b j else g j
  have h : outerTwo a b d g = L * R := by
    ext i j
    simp [outerTwo,L,R,Matrix.mul_apply,Fin.sum_univ_two]
  rw [h]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width L)

theorem small_lower : 6 ≤ F (Fin 3) 2 := by
  by_contra! h
  obtain ⟨A,B,D,G,C,E,hn,hs⟩ := Three.above_every_lower h
  let a (X : Three.Mat) := fun i : Fin 3 × Fin 3 => X i.1 i.2
  let M := outerTwo (a A) (a B) (a D) (a G)
  let X := M + cross (Matrix.of C) (Matrix.of E)
  have ht : trace X = Three.trace (Three.channels A B D G C E) := by
    rw [trace,Fintype.sum_prod_type]; rfl
  have he : energy X = Three.normSq (Three.channels A B D G C E) := by
    simp only [energy_entries, Fintype.sum_prod_type]
    rfl
  rw [← he] at hn
  rw [← he,← ht] at hs
  exact (not_lt_of_ge (ratio_le_F (Matrix.of C) (Matrix.of E) M (outerTwo_rank _ _ _ _) hn)) hs

end
end ATG
