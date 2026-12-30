import ATG.Shared.HeadSpec

/-! The two column tests retain the contribution of the missed skew direction. -/
namespace ATG.Shared
open Matrix Head
noncomputable section

private theorem bessel_skew (X : Basis2) (hX : Xᵀ * X = 1)
    (z : Grid → ℝ) (hz : z ⬝ᵥ z = 1) (hxz : Xᵀ *ᵥ z = 0) (y : Grid → ℝ) :
    norm2 (Xᵀ *ᵥ y) + (z ⬝ᵥ y)^2 ≤ norm2 y := by
  let u := Xᵀ *ᵥ y
  let p := X *ᵥ u
  have hpp : p ⬝ᵥ p = u ⬝ᵥ u := by
    unfold p
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hX, one_mulVec]
  have hyp : y ⬝ᵥ p = u ⬝ᵥ u := by
    unfold p
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hzp : z ⬝ᵥ p = 0 := by
    unfold p
    rw [dotProduct_mulVec, ← mulVec_transpose, hxz, zero_dotProduct]
  let r := y - p - (z ⬝ᵥ y) • z
  have hr : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [r, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm p y, dotProduct_comm y z, dotProduct_comm p z,
    hz, hzp, hpp, hyp] at hr
  change u ⬝ᵥ u + (z ⬝ᵥ y)^2 ≤ y ⬝ᵥ y
  linarith only [hr]

private def skewVec (f : HeadData) : Grid → ℝ :=
  fun p => ![![0,f.a,0],![-f.b,0,0],![0,0,0]] p.1 p.2

private def test₀ (f : HeadData) (x : Vec) (t : ℝ) : Grid → ℝ :=
  fun p => ![x p.1,0,![t*f.a,0,0] p.1] p.2

private def test₁ (f : HeadData) (x : Vec) (t : ℝ) : Grid → ℝ :=
  fun p => ![0,x p.1,![0,t*f.b,0] p.1] p.2

private theorem tests_split (f : HeadData) (x : Vec) (t : ℝ) :
    norm2 (f.Vᵀ *ᵥ x + t • f.m) =
      norm2 (f.Xᵀ *ᵥ test₀ f x t) + norm2 (f.Xᵀ *ᵥ test₁ f x t) := by
  have h₀ (i : J) : (f.Vᵀ *ᵥ x + t • f.m) (i,0) = (f.Xᵀ *ᵥ test₀ f x t) i := by
    simp [HeadData.V, HeadData.m, test₀, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  have h₁ (i : J) : (f.Vᵀ *ᵥ x + t • f.m) (i,1) = (f.Xᵀ *ᵥ test₁ f x t) i := by
    simp [HeadData.V, HeadData.m, test₁, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  simp only [norm2, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, h₀, h₁]
  ring

theorem cap_input : CapInput := by
  intro f hf x t
  obtain ⟨_, _, hab, hX, hmiss⟩ := hf
  have hz : skewVec f ⬝ᵥ skewVec f = 1 := by
    simp [skewVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    linarith only [hab]
  have hxz : f.Xᵀ *ᵥ skewVec f = 0 := by
    funext i
    simp [skewVec, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    linarith only [hmiss i]
  have h := add_le_add (bessel_skew _ hX _ hz hxz (test₀ f x t))
    (bessel_skew _ hX _ hz hxz (test₁ f x t))
  rw [HeadData.value, tests_split]
  suffices norm2 (test₀ f x t) + norm2 (test₁ f x t) =
      q (cap (f.b^2)) x + t^2 + (skewVec f ⬝ᵥ test₀ f x t)^2 +
        (skewVec f ⬝ᵥ test₁ f x t)^2 by linarith only [h, this]
  simp [norm2, test₀, test₁, skewVec, q, cap, weight, two_smul, mulVec,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  linear_combination (t^2 - (x 0)^2) * hab

end
end ATG.Shared
