import ATG.Shared.StrictSpec

/-! A common factor would have to attain both split estimates at once. -/
namespace ATG.Shared
open Matrix Head Compression
open scoped Kronecker
noncomputable section

open private unit_factor from ATG.Shared.Tail in
private theorem exact_split (P : Big) (C E : Three) (r : Vec) (hr : r ⬝ᵥ r = 1) :
    ∃ (h : Vec) (a : ℝ), h ⬝ᵥ h = 1 ∧
      score ((1-P)*cross C E) = score ((1-P)*cross (C*(1-vecMulVec r r)) E)
        + score ((1-P)*cross (vecMulVec (a • h) r) E) := by
  obtain ⟨h,a,hh,hz⟩ := unit_factor hr (C *ᵥ r)
  refine ⟨h,a,hh,?_⟩
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B := vecMulVec r r
  let L := I ⊗ₖ B
  have ls : Lᵀ = L := by
    change Iᵀ ⊗ₖ Bᵀ = I ⊗ₖ B
    unfold B I
    rw [transpose_one, transpose_vecMulVec]
  have ll : L*L = L := by
    unfold L I B
    rw [← mul_kronecker_mul, Matrix.one_mul, vecMulVec_mul_vecMulVec, hr, one_smul]
  have hc : 1-L = I ⊗ₖ (1-B) := by
    unfold L I
    rw [← one_kronecker_one (α := ℝ) (m := Fin 3) (n := Fin 3)]
    ext i j
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  have ht : C * B = vecMulVec (a • h) r := by
    unfold B
    rw [mul_vecMulVec, hz]
  rw [Tail.score_split ls ll, Matrix.mul_assoc, Matrix.mul_assoc, hc, cross_mul_kronecker]
  unfold L I
  rw [cross_mul_kronecker, Matrix.mul_one, ht]

private theorem rescale_tail (E : Three) (d z : ℝ) (hd : d ≠ 0) (h : Vec)
    (h0 : h 0 = 0) (h1 : h 1 = 0) :
    cross (vecMulVec (z • h) (unit 2)) E = cross (tailMat (z*h 2/d)) (d • E) := by
  have he : vecMulVec (z • h) (unit 2) = d • tailMat (z*h 2/d) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vecMulVec, unit, tailMat, h0, h1, mul_div_cancel₀ _ hd]
  rw [he]
  ext i j
  simp only [cross, Matrix.of_apply, smul_apply, smul_eq_mul]
  ring

open private missed from ATG.Shared.CutScore in
theorem tight_cut (level : LevelBound) (axis : AxisBound) (deficit : DeficitBound)
    (head : HeadBest) (last : TailBest) : StrictCut := by
  intro P C E a b d hp hb hab hs hc hz
  obtain ⟨X,hX,hpX⟩ := factor_P P hp
  let f : HeadData := ⟨a,b,X⟩
  have hf : f.Good := ⟨hb,hab,hs,hX,missed X a b hX (by rw [hpX]; exact hz)⟩
  have he : unit 2 ⬝ᵥ unit 2 = 1 := by simp [unit]
  obtain ⟨h,z,hh,split⟩ := exact_split P C E (unit 2) he
  have htail := Tail.scaled_cross_score_le hp.1 hp.2.1 hh he z E
  have hcross : cross (C*cut) E = cross f.dx (d • E) := by
    rw [hc]
    ext i j
    change (d • D a b) i.1 j.2 * E i.2 j.1 = D a b i.1 j.2 * (d • E) i.2 j.1
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfP : P = f.P := hpX.symm
  unfold cut at hcross
  rw [hcross,hfP] at split
  rw [hfP,tail_expansion f hf] at htail
  rw [hfP,split]
  by_contra! hle
  have hbest : f.Best (d • E) h := by
    unfold HeadData.Best
    linarith only [hle,htail,shared_head f hf (d • E) h hh]
  have hl := level f _ h hf hh hbest
  obtain ⟨h0,h1,thin⟩ := axis f h hf hh hl
  obtain ⟨hδ,ht,h22⟩ := deficit f hf hl.2
  obtain ⟨γ,hγ,hω⟩ := head f _ h hf thin hl hδ hbest
  have hd : d ≠ 0 := by
    intro h
    have ha := congrArg (fun A : Three => A 1 1) hγ
    simp [h,f] at ha
    exact hb.ne ha
  have hb' : score ((1-f.P)*cross (vecMulVec (z • h) (unit 2)) E) =
      1+f.S.trace := by
    have heq := hl.1
    unfold HeadData.loss at heq
    unfold HeadData.Best at hbest
    linarith only [hle,htail,heq,hbest]
  rw [rescale_tail E d z hd h h0 h1, hγ] at hb'
  obtain ⟨hu,htr⟩ := last f (z*h 2/d) γ hf thin h22 hb'
  have ht' : f.S.trace = f.delta := by
    linear_combination -htr - (z*h 2/d) * hω + (1+f.delta) * hu
  exact ht.ne ht'.symm
end
end ATG.Shared
