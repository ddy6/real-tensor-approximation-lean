import ATG.PlaneEnergyTail

/-! The loss test in the missed skew plane. -/
namespace ATG.PTest
open Matrix Finset
noncomputable section

namespace Energy

private theorem isometry (U : Mat) (hU : Uᵀ * U = 1) (x y : Vec) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dot_adj, mulVec_mulVec, hU, one_mulVec]

private theorem probe_dot (c x y : Vec) (U : Mat) (hU : Uᵀ * U = 1) (hx : x ⬝ᵥ x = 1) :
    probe c U x y ⬝ᵥ probe c U x y = N c y := by
  rw [probe, outer_dot, isometry U hU, hx, mul_one]
  rfl

private theorem probe_cross (c x y : Vec) (U A : Mat)
    (hc : pad c x ⬝ᵥ pad c y = 0) :
    probe c A x y ⬝ᵥ probe c U y x = 0 := by
  rw [probe, probe, outer_dot, dotProduct_comm (pad c y), hc, zero_mul]

private theorem probe_error (c e x y : Vec) (U W : Mat)
    (hU : Uᵀ * U = 1) (hx : x ⬝ᵥ x = 1) :
    probe c (Uᵀ-diagonal c * W * diagonal e)ᵀ x y ⬝ᵥ probe c U x y =
      N c y * (1-val c e U W x) := by
  rw [probe, probe, outer_dot, ← dot_adj (Uᵀ-diagonal c * W * diagonal e),
      sub_mulVec, dotProduct_sub, mulVec_mulVec x Uᵀ U, hU, one_mulVec, hx,
      ← mulVec_mulVec, ← mulVec_mulVec, dot_adj, diagonal_transpose]
  rfl

theorem normalized (c x y : Vec) (U H : Mat) (b : ℝ) (hU : Uᵀ * U = 1)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hcx : pad c x ⬝ᵥ pad c y = 0)
    (hn : energy (diagonal c * H * Uᵀ) = 1)
    (hh : H = b • (vecMulVec y x - vecMulVec x y)) :
    b^2 * N c y + b^2 * N c x = 1 := by
  rw [← flat_energy, flat_decomp c x y Uᵀ H b hh, transpose_transpose] at hn
  simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
    smul_eq_mul, probe_dot c x y U hU hx, probe_dot c y x U hU hy,
    probe_cross c x y U U hcx, probe_cross c y x U U ((dotProduct_comm _ _).trans hcx)] at hn
  linarith only [hn]

private theorem pad_pos (c x : Vec) (hc : ∀ i, 0 < c i) (hx : x ⬝ᵥ x = 1) :
    0 < N c x := by
  refine lt_of_le_of_ne (dot_nonneg _) ?_
  intro he
  have hh := dotProduct_self_eq_zero.mp he.symm
  have hz : x = 0 := by
    funext i
    have hi := congrFun hh i
    rw [mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hc i).ne'
  rw [hz, zero_dotProduct] at hx
  exact zero_ne_one hx

theorem index_range (c x y : Vec) (b : ℝ) (hc : ∀ i, 0 < c i)
    (hx : x ⬝ᵥ x = 1) (hord : N c x ≤ N c y)
    (hsum : b^2 * N c y + b^2 * N c x = 1) :
    1/2 ≤ b^2 * N c y ∧ b^2 * N c y < 1 := by
  have hh := mul_le_mul_of_nonneg_left hord (sq_nonneg b)
  have hb : b^2 ≠ 0 := by
    intro he
    rw [he, zero_mul, zero_mul, zero_add] at hsum
    exact zero_ne_one hsum
  have hp := mul_pos (lt_of_le_of_ne (sq_nonneg b) (Ne.symm hb)) (pad_pos c x hc hx)
  constructor <;> linarith only [hh, hp, hsum]

private theorem expand_u (c e x y : Vec) (U W : Mat) (b a d : ℝ)
    (hU : Uᵀ * U = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hcx : pad c x ⬝ᵥ pad c y = 0) :
    let R := Uᵀ-diagonal c * W * diagonal e
    (b • (probe c Rᵀ x y - probe c Rᵀ y x)) ⬝ᵥ
      mixed b a d (probe c U x y) (probe c U y x) =
        a * (b^2*N c y) * (1-val c e U W x) +
        d * (b^2*N c x) * (1-val c e U W y) := by
  dsimp only
  simp only [mixed, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
    smul_eq_mul, probe_error c e x y U W hU hx, probe_error c e y x U W hU hy,
    probe_cross c x y U _ hcx, probe_cross c y x U _ ((dotProduct_comm _ _).trans hcx)]
  ring

private theorem fraction (b m n p : ℝ) (h : 0 < b^2 * m) :
    (b^2*n)^2*(m*p)/(b^2*m) = b^2*(n^2*p) := by
  apply (div_eq_iff h.ne').mpr
  ring

private theorem dual_probe (c x y : Vec) (U : Mat) (b a d : ℝ)
    (hU : Uᵀ * U = 1) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hcx : pad c x ⬝ᵥ pad c y = 0) :
    dual (b • (probe c U x y - probe c U y x)) (mixed b a d (probe c U x y) (probe c U y x)) =
      Angle.b a * (b^2*N c y) + Angle.b d * (b^2*N c x) := by
  rw [dual_terms, probe_dot c x y U hU hx, probe_dot c y x U hU hy,
      probe_cross c x y U U hcx]
  ring

/-- The two-weight loss from the skew direction. The inputs r and s are
the squared lengths of its two orthogonal components. -/
theorem fixed_loss (f : Frame Grid) (c e : Vec) (U W H : Mat) (x y : Vec) (b : ℝ)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U) (hU : Uᵀ * U = 1)
    (hs : Hᵀ = -H) (hn : energy (diagonal c * H * Uᵀ) = 1)
    (hp : f.P *ᵥ (fun a => (diagonal c * H * Uᵀ) a.1 a.2) = 0)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (hcx : pad c x ⬝ᵥ pad c y = 0)
    (hh : H = b • (vecMulVec y x - vecMulVec x y))
    (hr : 0 < b^2*N c y) (hs' : 0 < b^2*N c x)
    (a d : ℝ) (ha : 0 < a) (ha' : a < 1) (hd : 0 < d) (hd' : d < 1)
    (hangle : rho e U x y * (a+d-a*d)^2 ≤ Angle.b a * Angle.b d) :
    let r := b^2*N c y
    let s := b^2*N c x
    Angle.b a*(r+r^2*p2 c e U x/s) + Angle.b d*(s+s^2*p2 c e U y/r) -
      2*a*r*(1-val c e U W x)-2*d*s*(1-val c e U W y) ≤ energy f.Δ := by
  let p := probe c U x y
  let q := probe c U y x
  let R := Uᵀ - diagonal c * W * diagonal e
  let Z := diagonal c * H * Uᵀ
  have hz : flat Z ⬝ᵥ flat Z = 1 := (flat_energy Z).trans hn
  have hZ : flat Z = b • (p - q) := by
    unfold Z p q
    rw [flat_decomp c x y Uᵀ H b hh, transpose_transpose]
  have hdelta : f.Δᵀ *ᵥ flat Z = f.J *ᵥ flat (diagonal c * H * R) - f.E *ᵥ flat Z :=
    f.skew_delta_action c e U W H ht hv hU hs hp
  have hmain := dual_loss f _ (mixed b a d p q) _ hz hdelta
  rw [hZ, flat_decomp c x y R H b hh, dual_probe c x y U b a d hU hx hy hcx,
      expand_u c e x y U W b a d hU hx hy hcx] at hmain
  have htail := dual_tail f c e x y U ht hx hy hxy hcx b a d ha ha' hd hd' hangle
  dsimp only
  rw [p2, p2, fraction _ _ _ _ hs', fraction _ _ _ _ hr]
  unfold p q at hmain
  linarith only [hmain,htail]

end Energy

/-- From a product frame with ordinary budget two, produce the two unit
directions and the lower bound on the square error for every admissible
choice of test weights. No nonsingularity of the second factor is required. -/
theorem plane_loss (f : Frame (Fin 3 × Fin 3)) (c e : Vec) (U W : Mat)
    (ht : ∀ a, f.t a = c a.1 * e a.2) (hv : f.V = cross W U)
    (hU : Uᵀ * U = 1) (hc : ∀ i, 0 < c i) (htr : f.P.trace = 2) :
    ∃ (x y : Vec) (b : ℝ),
      x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧
      (diagonal c *ᵥ x) ⬝ᵥ (diagonal c *ᵥ y) = 0 ∧
      (let r := b^2*N c y
       1/2 ≤ r ∧ r < 1 ∧ 1-r = b^2*N c x ∧
       ∀ a d : ℝ, 0 < a → a < 1 → 0 < d → d < 1 →
       rho e U x y * (a+d-a*d)^2 ≤ Angle.b a * Angle.b d →
       Angle.b a*(r+r^2*p2 c e U x/(1-r)) +
        Angle.b d*((1-r)+(1-r)^2*p2 c e U y/r) -
        2*a*r*(1-val c e U W x)-2*d*(1-r)*(1-val c e U W y) ≤ energy f.Δ) := by
  obtain ⟨H,hs,hn,hp⟩ := skew_kernel c U f.P hc hU f.pp htr
  have hn' : energy (diagonal c * H) = 1 := by
    simpa only [energy_right (U := Uᵀ) (by rw [transpose_transpose, hU])] using hn
  obtain ⟨x,y,b,hx,hy,hxy,hcx,hord,hh⟩ := skew_basis c H hs hn'
  have hsum := Energy.normalized c x y U H b hU hx hy hcx hn hh
  obtain ⟨hr,hr'⟩ := Energy.index_range c x y b hc hx hord hsum
  have heq : 1-b^2*N c y = b^2*N c x := by linarith only [hsum]
  refine ⟨x,y,b,hx,hy,hxy,hcx,hr,hr',heq,?_⟩
  intro a d ha ha' hd hd' hangle
  rw [heq]
  exact Energy.fixed_loss f c e U W H x y b ht hv hU hs hn hp hx hy hxy hcx hh
    (by linarith only [hr]) (by linarith only [hr',heq]) a d ha ha' hd hd' hangle

end
end ATG.PTest
