import ATG.Interpretation

/-! Exact equivalence between ordinary matrix rank and an explicit bank
of ordinary channels. Padding also covers zero rank and zero budget. -/
namespace ATG
open Matrix Module
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Factor through a space of precisely m coordinates. Restriction from
m coordinates to the image basis is surjective, so a section gives padding. -/
theorem rank_iff_factorization (M : Matrix ι ι ℝ) (m : ℕ) :
    M.rank ≤ m ↔ ∃ (A : Matrix ι (Fin m) ℝ) (B : Matrix (Fin m) ι ℝ), M = A * B := by
  constructor
  · intro hr
    let S := LinearMap.range M.mulVecLin
    let e : S ≃ₗ[ℝ] (Fin M.rank → ℝ) := (Module.finBasis ℝ S).equivFun
    let f := LinearMap.funLeft ℝ ℝ (Fin.castLE hr)
    have hs : Function.Surjective f :=
      LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective hr)
    obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
    let L := S.subtype ∘ₗ e.symm.toLinearMap ∘ₗ f
    let R := g ∘ₗ e.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict
    refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
      Matrix.toLin'_apply']
    apply LinearMap.ext
    intro x
    have hfg (y : Fin M.rank → ℝ) : f (g y) = y := LinearMap.congr_fun hg y
    simp only [L,R,LinearMap.comp_apply,LinearEquiv.coe_coe,hfg,
      LinearEquiv.symm_apply_apply]
    rfl
  · rintro ⟨A,B,rfl⟩
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width A)

/-- Entries are indexed by the four original coordinates. -/
theorem rank_iff_channels (M : Matrix (ι × ι) (ι × ι) ℝ) (m : ℕ) :
    M.rank ≤ m ↔ ∃ A B : Fin m → Matrix ι ι ℝ, ∀ i j k l,
      M (i,j) (k,l) = ∑ s, A s i j * B s k l := by
  rw [rank_iff_factorization]
  constructor
  · rintro ⟨L,R,rfl⟩
    exact ⟨fun s => Matrix.of (fun i j => L (i,j) s),
      fun s => Matrix.of (fun k l => R s (k,l)), fun _ _ _ _ => Matrix.mul_apply⟩
  · rintro ⟨A,B,h⟩
    refine ⟨Matrix.of (fun i s => A s i.1 i.2), Matrix.of (fun s j => B s j.1 j.2), ?_⟩
    ext ⟨i,j⟩ ⟨k,l⟩
    exact h i j k l

/-- The raw finite tensor with m ordinary summands and one crossed summand. -/
def channelTensor {m : ℕ} (A B : Fin m → Matrix ι ι ℝ) (C E : Matrix ι ι ℝ) :
    Matrix (ι × ι) (ι × ι) ℝ :=
  Matrix.of fun i j => (∑ s, A s i.1 i.2 * B s j.1 j.2) + C i.1 j.2 * E i.2 j.1

def channelRatios (ι : Type*) [Fintype ι] (m : ℕ) : Set ℝ :=
  {s | ∃ (A B : Fin m → Matrix ι ι ℝ) (C E : Matrix ι ι ℝ),
    channelTensor A B C E ≠ 0 ∧
    s = (trace (channelTensor A B C E))^2 / energy (channelTensor A B C E)}

theorem ratios_eq_channelRatios (m : ℕ) : ratios ι m = channelRatios ι m := by
  ext s
  constructor
  · rintro ⟨C,E,M,hr,hn,hs⟩
    obtain ⟨A,B,h⟩ := (rank_iff_channels M m).mp hr
    have heq : channelTensor A B C E = M + cross C E := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [channelTensor, cross, of_apply, add_apply, h]
    exact ⟨A,B,C,E,by rwa [heq], by rwa [heq]⟩
  · rintro ⟨A,B,C,E,hn,hs⟩
    let M : Matrix (ι × ι) (ι × ι) ℝ :=
      Matrix.of fun i j => ∑ s, A s i.1 i.2 * B s j.1 j.2
    have hr := (rank_iff_channels M m).mpr ⟨A,B,fun _ _ _ _ => rfl⟩
    exact ⟨C,E,M,hr,hn,hs⟩

/-- The optimization over the original ordinary and crossed factors agrees
with the matrix score supremum for every finite, nonempty index type. -/
theorem F_channel_ratios [Nonempty ι] (m : ℕ) : F ι m = sSup (channelRatios ι m) := by
  rw [ratio_equivalence, ratios_eq_channelRatios]

end
end ATG
