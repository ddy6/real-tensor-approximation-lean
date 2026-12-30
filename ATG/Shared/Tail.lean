import ATG.Compression
import ATG.SmallCoordinates

/-! A projected operator supported between two commuting projections.
The auxiliary output projector may be padded to the full rank of the
unprojected output projection. -/
namespace ATG.Tail
open Matrix
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem pair_energy {R L : Matrix ι ι ℝ} (rs : Rᵀ = R) (rr : R * R = R)
    (ls : Lᵀ = L) (ll : L * L = L) : energy (R * L) = trace (R * L) := by
  rw [energy_projection rs rr, ls, Matrix.mul_assoc, trace_mul_comm L (R * L),
    Matrix.mul_assoc, ll]

private theorem score_le {R L B : Matrix ι ι ℝ} (rs : Rᵀ = R) (rr : R * R = R)
    (ls : Lᵀ = L) (ll : L * L = L) (rb : R * B = B) (bl : B * L = B) :
    score B ≤ trace (R * L) := by
  have he := energy_nonneg (R * L - B)
  rw [energy_sub, pair_energy rs rr ls ll, transpose_mul, ls, rs,
    Matrix.mul_assoc, rb, trace_mul_comm L B, bl] at he
  unfold score
  linarith only [he]

variable [DecidableEq ι]

/-- Projecting outputs by the complement of P increases the two-sided
score ceiling by at most the overlap of P with H(1-L). -/
theorem projected_score_le {P H L Y : Matrix ι ι ℝ} {m : ℕ}
    (ps : Pᵀ = P) (pp : P*P = P) (h : Compression.Projector H m)
    (ls : Lᵀ = L) (ll : L*L = L) (hl : H*L = L*H)
    (hy : H*Y = Y) (yl : Y*L = Y) :
    score ((1-P)*Y) ≤ trace (H*L) + trace (P*(H*(1-L))) := by
  let Q := 1-P
  let K := 1-L
  let F := H*K
  have qs : Qᵀ = Q := by unfold Q; rw [transpose_sub, transpose_one, ps]
  have qq : Q*Q = Q := by
    unfold Q
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, pp, sub_self, sub_zero]
  have ks : Kᵀ = K := by unfold K; rw [transpose_sub, transpose_one, ls]
  have kk : K*K = K := by
    unfold K
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ll, sub_self, sub_zero]
  have kh : K*H = H*K := by
    unfold K
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hl]
  have fs : Fᵀ = F := by unfold F; rw [transpose_mul, ks, h.1, kh]
  have fk : F*K = F := by unfold F; rw [Matrix.mul_assoc, kk]
  have ff : F*F = F := by
    unfold F
    rw [← Matrix.mul_assoc, Matrix.mul_assoc H K H, kh, ← Matrix.mul_assoc H H K,
        h.2.1, Matrix.mul_assoc, kk]
  obtain ⟨R,rs,rr,rqh,rt⟩ := exists_complement (Q*H) m
    ((rank_mul_le_right _ _).trans h.rank.le) (h.rank ▸ rank_le_card_width H)
  have ry : R*(Q*Y) = Q*Y := by
    have hd := congrArg (fun A => A * Y) rqh
    simpa only [Matrix.mul_assoc, hy] using hd
  have rf : R*(Q*F) = Q*F := by
    unfold F
    rw [← Matrix.mul_assoc Q H K, ← Matrix.mul_assoc, rqh]
  have he := energy_nonneg (R*K - Q*F)
  rw [energy_sub, pair_energy rs rr ks kk, pair_energy qs qq fs ff,
    transpose_mul, ks, rs, Matrix.mul_assoc K R, rf, trace_mul_comm K (Q*F),
    Matrix.mul_assoc Q F K, fk] at he
  have hs := score_le rs rr ls ll ry (by rw [Matrix.mul_assoc, yl])
  have ht : trace (R*K) = trace H - trace (R*L) := by
    unfold K
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, rt, h.2.2]
  have hf : trace (Q*F) = trace H - trace (H*L) - trace (P*(H*(1-L))) := by
    unfold Q F K
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Matrix.mul_sub, Matrix.mul_one, trace_sub]
  change score (Q*Y) ≤ _
  linarith only [he,hs,ht,hf]

open scoped Kronecker

/-- Tail estimate for an arbitrary second crossed factor. No alignment of
the unit vectors with a distinguished basis is required. -/
theorem cross_score_le {P : Matrix (ι × ι) (ι × ι) ℝ} (ps : Pᵀ = P) (pp : P*P = P)
    {h r : ι → ℝ} (hh : h ⬝ᵥ h = 1) (hr : r ⬝ᵥ r = 1) (E : Matrix ι ι ℝ) :
    score ((1-P)*cross (vecMulVec h r) E) ≤
      1 + trace (P * (vecMulVec h h ⊗ₖ (1 - vecMulVec r r))) := by
  let A := vecMulVec h h
  let B := vecMulVec r r
  let I : Matrix ι ι ℝ := 1
  let H := A ⊗ₖ I
  let L := I ⊗ₖ B
  have hH : Compression.Projector H (Fintype.card ι) := by
    refine ⟨?_,?_,?_⟩
    · change Aᵀ ⊗ₖ Iᵀ = A ⊗ₖ I
      unfold A I
      rw [transpose_one, transpose_vecMulVec]
    · unfold H A I
      rw [← mul_kronecker_mul, Matrix.one_mul, vecMulVec_mul_vecMulVec, hh, one_smul]
    · unfold H A I
      rw [trace_kronecker, trace_vecMulVec, hh, one_mul, trace_one]
  have ls : Lᵀ = L := by
    change Iᵀ ⊗ₖ Bᵀ = I ⊗ₖ B
    unfold B I
    rw [transpose_one, transpose_vecMulVec]
  have ll : L*L = L := by
    unfold L I B
    rw [← mul_kronecker_mul, Matrix.one_mul, vecMulVec_mul_vecMulVec, hr, one_smul]
  have hl : H*L = A ⊗ₖ B := by
    unfold H L I
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hc : H*L = L*H := by
    rw [hl]
    unfold H L I
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hy : H * cross (vecMulVec h r) E = cross (vecMulVec h r) E := by
    unfold H A I
    rw [kronecker_mul_cross, Matrix.one_mul, vecMulVec_mul_vecMulVec, hh, one_smul]
  have yl : cross (vecMulVec h r) E * L = cross (vecMulVec h r) E := by
    unfold L B I
    rw [cross_mul_kronecker, Matrix.mul_one, vecMulVec_mul_vecMulVec, hr, one_smul]
  have jt : trace (H*L) = 1 := by
    rw [hl, trace_kronecker]
    unfold A B
    rw [trace_vecMulVec, trace_vecMulVec, hh, hr, one_mul]
  have jf : H*(1-L) = A ⊗ₖ (1-B) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hl]
    unfold H I
    ext i j
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  have ht := projected_score_le ps pp hH ls ll hc hy yl
  rw [jt, jf] at ht
  exact ht

theorem score_split {L : Matrix ι ι ℝ} (ls : Lᵀ = L) (ll : L*L = L) (X : Matrix ι ι ℝ) :
    score X = score (X*(1-L)) + score (X*L) := by
  have he := energy_split ls ll Xᵀ
  rw [← energy_transpose ((1-L)*Xᵀ), ← energy_transpose (L*Xᵀ),
      transpose_mul, transpose_mul, transpose_transpose, transpose_sub,
      transpose_one, ls, energy_transpose] at he
  have ht : trace (X*(1-L)) = trace X - trace (X*L) := by
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub]
  unfold score
  linarith only [he,ht]

omit [DecidableEq ι] in
private theorem unit_factor {r : ι → ℝ} (hr : r ⬝ᵥ r = 1) (z : ι → ℝ) :
    ∃ (h : ι → ℝ) (a : ℝ), h ⬝ᵥ h = 1 ∧ z = a • h := by
  by_cases hz : z = 0
  · exact ⟨r,0,hr,by rw [zero_smul, hz]⟩
  have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  let a := Real.sqrt (z ⬝ᵥ z)
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  refine ⟨a⁻¹ • z,a,?_,(smul_inv_smul₀ ha.ne' z).symm⟩
  unfold a
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- The tail column may be scaled by any real number, including zero. -/
theorem scaled_cross_score_le {P : Matrix (ι × ι) (ι × ι) ℝ} (ps : Pᵀ = P) (pp : P*P = P)
    {h r : ι → ℝ} (hh : h ⬝ᵥ h = 1) (hr : r ⬝ᵥ r = 1) (a : ℝ) (E : Matrix ι ι ℝ) :
    score ((1-P)*cross (vecMulVec (a • h) r) E) ≤
      1 + trace (P * (vecMulVec h h ⊗ₖ (1 - vecMulVec r r))) := by
  have ht : cross (vecMulVec (a • h) r) E = cross (vecMulVec h r) (a • E) := by
    ext i j
    simp only [cross, of_apply, vecMulVec_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
    ring
  rw [ht]
  exact cross_score_le ps pp hh hr (a • E)

/-- Split off any input direction r from the first crossed factor, including
a direction killed by C. The remaining head uses the original E. -/
theorem split_cross_le {P : Matrix (ι × ι) (ι × ι) ℝ} (ps : Pᵀ = P) (pp : P*P = P)
    {r : ι → ℝ} (hr : r ⬝ᵥ r = 1) (C E : Matrix ι ι ℝ) :
    ∃ h : ι → ℝ, h ⬝ᵥ h = 1 ∧
      score ((1-P) * cross C E) ≤ score ((1-P) * cross (C * (1 - vecMulVec r r)) E)
        + 1 + trace (P * (vecMulVec h h ⊗ₖ (1 - vecMulVec r r))) := by
  obtain ⟨h,a,hh,hz⟩ := unit_factor hr (C *ᵥ r)
  refine ⟨h,hh,?_⟩
  let I : Matrix ι ι ℝ := 1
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
    rw [← one_kronecker_one (α := ℝ) (m := ι) (n := ι)]
    ext i j
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  have ht : C * B = vecMulVec (a • h) r := by
    unfold B
    rw [mul_vecMulVec, hz]
  rw [score_split ls ll, Matrix.mul_assoc, Matrix.mul_assoc, hc, cross_mul_kronecker]
  unfold L I
  rw [cross_mul_kronecker, Matrix.mul_one, ht, add_assoc]
  exact add_le_add le_rfl (scaled_cross_score_le ps pp hh hr a E)

end
end ATG.Tail
