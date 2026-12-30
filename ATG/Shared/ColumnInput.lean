import ATG.Shared.HeadSpec

/-! Compressing the two off-diagonal entries into their shared unit coordinate. -/
namespace ATG.Shared
open Matrix
noncomputable section

private def sharedP (f : HeadData) (i : J) := f.a*f.X (1,0) i + f.b*f.X (0,1) i

private theorem recover_a (f : HeadData) (hf : f.Good) (i : J) :
    f.a*sharedP f i = f.X (1,0) i := by
  unfold sharedP
  linear_combination f.X (1,0) i * hf.2.2.1 + f.b * hf.2.2.2.2 i

private theorem recover_b (f : HeadData) (hf : f.Good) (i : J) :
    f.b*sharedP f i = f.X (0,1) i := by
  unfold sharedP
  linear_combination f.X (0,1) i * hf.2.2.1 - f.a * hf.2.2.2.2 i

private def compressed (f : HeadData) (i : J) : Row :=
  ![f.X (0,0) i, sharedP f i, f.X (1,1) i, f.X (2,0) i,
    f.X (2,1) i, f.X (0,2) i, f.X (1,2) i, f.X (2,2) i]

private theorem compressed_pair (f : HeadData) (hf : f.Good) :
    IsPair (compressed f 0) (compressed f 1) := by
  intro c d
  have hiso : norm2 (f.X *ᵥ ![c,d]) = c^2+d^2 := by
    unfold norm2
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hf.2.2.2.1, one_mulVec]
    simp [dotProduct, Fin.sum_univ_two, sq]
  rw [← hiso]
  simp [size, compressed, norm2, dotProduct, mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.sum_univ_two, ← recover_a f hf, ← recover_b f hf]
  linear_combination -(c*sharedP f 0+d*sharedP f 1)^2 * hf.2.2.1

private def inputs (f : HeadData) (h : Vec) (u v m n : ℝ) : Data :=
  ⟨f.a,f.b,u,v,m,n,h 0,h 1,h 2⟩

private def contribution (f : HeadData) (h : Vec) (u v m n : ℝ) (ij : Four) : ℝ :=
  ((f.Vᵀ *ᵥ ![u,1,0] + m • f.m) ij)^2 + ((f.Vᵀ *ᵥ ![v,0,1] + n • f.m) ij)^2 +
    ((f.Vᵀ *ᵥ h) ij)^2 - norm2 (f.Vᵀ ij)

private theorem compressed_qual (f : HeadData) (hf : f.Good) (h : Vec) (u v m n : ℝ)
    (i : J) :
    (inputs f h u v m n).qual (compressed f i) =
      contribution f h u v m n (i,0) + contribution f h u v m n (i,1) := by
  simp [inputs, Data.qual, compressed, recover_a f hf, recover_b f hf, Data.block,
    Data.out1, Data.out2, contribution, HeadData.V, HeadData.m, mulVec, norm2, dotProduct,
    Fin.sum_univ_three, show (1 : J).castSucc = (1 : I) from rfl]
  ring

private theorem sum_contribution (f : HeadData) (h : Vec) (u v m n : ℝ) :
    ∑ ij, contribution f h u v m n ij =
      f.value ![u,1,0] m + f.value ![v,0,1] n + (m^2+n^2) - f.loss h := by
  have hs : q f.S h = norm2 (f.Vᵀ *ᵥ h) := by
    rw [q, HeadData.S, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, norm2]
  have ht : f.S.trace = ∑ ij, norm2 (f.Vᵀ ij) := by
    rw [HeadData.S, trace_mul_comm]
    rfl
  simp only [contribution, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    HeadData.value, HeadData.loss, hs, ht, norm2, dotProduct, sq]
  ring

theorem column_input (plane : PlaneBound) : ColumnInput := by
  intro f hf h hh u v m n
  have hg : (inputs f h u v m n).Good := by
    refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
    simpa only [inputs, norm2, dotProduct, Fin.sum_univ_three, sq] using hh
  have hp := plane _ _ _ hg (compressed_pair f hf)
  rw [compressed_qual f hf, compressed_qual f hf] at hp
  have he := sum_contribution f h u v m n
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at he
  rw [he] at hp
  simp only [inputs, Data.C, Data.V, Data.M] at hp
  linarith only [hp]

end
end ATG.Shared
