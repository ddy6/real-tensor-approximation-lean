import ATG.Shared.StrictSpec
import ATG.Shared.Unrestricted

/-! At score six the first crossed factor has full rank, so the strict
cut estimate applies directly in singular coordinates. -/
namespace ATG.Shared
open Matrix Head Compression

private theorem strict_diagonal_score (cutTest : StrictCut) (P : Big) (c : Vec) (E : Three)
    (hp : Projector P 2) (hc : ∀ i, 0 < c i) :
    score ((1-P) * cross (diagonal c) E) < 4 := by
  obtain ⟨H,hH,hn,hz⟩ := skew_kernel c 1 P hc (by simp) hp.2.1 (by simpa using hp.2.2)
  simp only [transpose_one, Matrix.mul_one] at hn hz
  obtain ⟨U,V,a,b,d,t,hu,hv,hb,hab,hs,ht,head,sk⟩ := skew_coords c H hc hH hn
  obtain ⟨hq,he,hm⟩ := change_basis P U V hp hu hv
  have hm' := hm (diagonal c*H) hz
  rw [sk, show flat (t • skew a b) = t • flat (skew a b) from rfl,
    Matrix.mulVec_smul] at hm'
  rw [he]
  exact cutTest _ _ _ a b d hq hb hab hs head ((smul_eq_zero.mp hm').resolve_left ht)

theorem strict_score_of (cutTest : StrictCut) (C E : Three) (M : Big) (hr : M.rank ≤ 2) :
    score (M + cross C E) < 6 := by
  by_contra! hs
  have hC := (ranks_at_six C E M hr hs).2.1
  obtain ⟨P,ps,pp,hf,ht⟩ := exists_complement M 2 hr (by decide)
  have hp : Projector P 2 := ⟨ps,pp,ht⟩
  obtain ⟨U,V,c,hu,_,hv,hv',hc,hcv⟩ := exists_real_svd C
  have hpos : ∀ i, 0 < c i := by
    classical
    have hfull : 3 ≤ (diagonal c).rank := by
      have h : C = U * diagonal c * Vᵀ := by
        rw [← hcv, Matrix.mul_assoc, hv', Matrix.mul_one]
      apply hC.ge.trans
      rw [h]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    rw [Matrix.rank_diagonal] at hfull
    intro i
    refine lt_of_le_of_ne (hc i) ?_
    intro hz
    have hlt := Fintype.card_subtype_lt (p := fun j => c j ≠ 0) (x := i) (not_not.mpr hz.symm)
    exact (not_lt_of_ge hfull) (by simpa [I] using hlt)
  obtain ⟨hq,he,_⟩ := change_basis P U V hp hu hv
  have hd := dominated hp hf (cross C E)
  rw [he, Matrix.mul_assoc Uᵀ C V, hcv, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hd
  norm_num at hd
  linarith only [hs,hd,strict_diagonal_score cutTest _ c (Vᵀ*E*U) hq hpos]

end ATG.Shared
