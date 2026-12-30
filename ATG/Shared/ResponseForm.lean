import ATG.Shared.HeadSpec

/-! Completing the square in the three-vector response. -/
namespace ATG.Shared
open Matrix Head
noncomputable section

/-- The cap gives a contraction after multiplying on both sides by B.
The unused part of the cap contributes the square of 1 − B². -/
private theorem cap_contraction {B W : Three} {l : ℝ}
    (hB : Bᵀ = B) (hK : B * B = weight l) (hc : (cap l - W).PosSemidef)
    (v : Vec) : q W (B *ᵥ v) ≤ norm2 v := by
  have hgap : (1 - B * W * B).PosSemidef := by
    have ht : (1 - weight l)ᵀ = 1 - weight l := by simp [weight]
    have he : 1 - B * W * B =
        (1 - weight l)ᵀ * (1 - weight l) + Bᵀ * (cap l - W) * B := by
      rw [ht, hB, cap, ← hK, two_smul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [he]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (1 - weight l)).add (hc.conjTranspose_mul_mul_same B)
  have h := hgap.2 v
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hB] at h
  exact h

private theorem square_bound {B W : Three} (hB : Bᵀ = B) (hW : Wᵀ = W)
    (z v : Vec) (hv : q W (B *ᵥ v) ≤ norm2 v) :
    let u := B *ᵥ (W *ᵥ z)
    q W (z + B *ᵥ v) - norm2 (u + v) ≤ (z - B *ᵥ u) ⬝ᵥ (W *ᵥ z) := by
  intro u
  have hm (d : Vec) : (B *ᵥ d) ⬝ᵥ (W *ᵥ z) = u ⬝ᵥ d := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hB]
  have hm' : z ⬝ᵥ (W *ᵥ (B *ᵥ v)) = u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm, hm]
  unfold q norm2 at hv ⊢
  simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct, hm, hm',
    dotProduct_comm v u]
  linarith only [hv]

theorem response_form : ResponseForm := by
  intro a b W hb hab hs hw hc x y
  have hB : (D a b)ᵀ = D a b := diagonal_transpose _
  have hK : D a b * D a b = weight (b^2) := by
    rw [D, diagonal_mul_diagonal, weight]
    congr 1
    funext i
    fin_cases i <;> simp [sq]
    linarith only [hs]
  have hW : Wᵀ = W := by simpa only [conjTranspose_eq_transpose_of_trivial] using hw.1.eq
  have ht : (1 - weight (b^2))ᵀ = 1 - weight (b^2) := by simp [weight]
  have hl : b^2 < 1 := by nlinarith
  have hu := isUnit_iff_ne_zero.mpr (gram_pos (sq_pos_of_pos hb) hl hc).ne'
  let T := 1 - weight (b^2)
  let z := (gram (b^2) W)⁻¹ *ᵥ (T *ᵥ x)
  let u := D a b *ᵥ (W *ᵥ z)
  have hz : T *ᵥ x = z - D a b *ᵥ u := by
    have he : gram (b^2) W *ᵥ z = T *ᵥ x := by
      unfold z
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
    rw [← he, gram, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hK, ← mulVec_mulVec]
  have hr : q (response (b^2) W) x = (T *ᵥ x) ⬝ᵥ (W *ᵥ z) := by
    rw [q, response, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, ht]
  have hy : T *ᵥ x + D a b *ᵥ y = z + D a b *ᵥ (y - u) := by
    rw [hz, mulVec_sub]
    abel
  rw [hr, hy, hz]
  have h := square_bound hB hW z (y - u) (cap_contraction hB hK hc (y - u))
  change q W (z + D a b *ᵥ (y - u)) - norm2 (u + (y - u)) ≤ _ at h
  rwa [add_sub_cancel] at h

end
end ATG.Shared
