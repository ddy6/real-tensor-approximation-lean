import ATG.Shared.ReductionSpec

/-! A missed skew direction selects the split, before the second crossed
factor is tested. -/
namespace ATG.Shared
open Matrix Head Compression
noncomputable section

theorem diagonal_score (basis : ChangeBasis) (coords : SkewCoords) (cutTest : CutScore) :
    DiagScore := by
  intro P c E hp hc
  obtain ⟨H,hH,hn,hz⟩ := skew_kernel c 1 P hc (by simp) hp.2.1 (by simpa using hp.2.2)
  simp only [transpose_one, Matrix.mul_one] at hn hz
  obtain ⟨U,V,a,b,d,t,hu,hv,hb,hab,hs,ht,head,sk⟩ := coords c H hc hH hn
  obtain ⟨hq,he,hm⟩ := basis P U V hp hu hv
  have hm' := hm (diagonal c*H) hz
  rw [sk, show flat (t • skew a b) = t • flat (skew a b) from rfl,
    Matrix.mulVec_smul] at hm'
  rw [he]
  exact cutTest _ _ _ a b d hq hb hab hs head ((smul_eq_zero.mp hm').resolve_left ht)

theorem equality_of_general (general : GeneralScore) : F (Fin 3) 2 = 6 := by
  refine le_antisymm (F_le ?_) small_lower
  intro C E M hm
  obtain ⟨P,ps,pp,hf,ht⟩ := exists_complement M 2 hm (by decide)
  have hp : Projector P 2 := ⟨ps,pp,ht⟩
  have hs := dominated hp hf (cross C E)
  norm_num at hs
  linarith only [hs,general P C E hp]
end
end ATG.Shared
