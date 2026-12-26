import PowerRescale

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V G H : Matrix O O ℂ}
  {s P : ℝ} {β : Option ℝ}

theorem scalar_expectation (hu : U.PosSemidef) (hv : V.PosSemidef)
    (eq : (U+V) * G * (U+V) = (U+V)*(U+V)) :
    (G*V).trace = V.trace := by
  let S := U + V
  have k (v : O → ℂ) (z : S *ᵥ v = 0) : V *ᵥ v = 0 := by
    apply hv.dotProduct_mulVec_zero_iff.mp
    have t := (hu.add hv).dotProduct_mulVec_zero_iff.mpr z
    rw [add_mulVec,dotProduct_add] at t
    exact le_antisymm
      ((le_add_of_nonneg_left (hu.dotProduct_mulVec_nonneg v)).trans t.le)
      (hv.dotProduct_mulVec_nonneg v)
  let A := G-1
  have a : S * A * S = 0 := by
    rw [show A = G-1 from rfl,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_eq_zero]
    exact eq
  have b := transfer hv (hu.add hv) k (S*A) a
  have c := congrArg Matrix.conjTranspose b
  rw [conjTranspose_mul,conjTranspose_mul,(hu.add hv).isHermitian.eq,hv.isHermitian.eq,
    ← Matrix.mul_assoc] at c
  have t := transfer hv (hu.add hv) k (V*Aᴴ)
    (by simpa only [conjTranspose_zero] using c)
  have y : V * A * V = 0 := by
    have l := congrArg Matrix.conjTranspose t
    simpa only [conjTranspose_mul,hv.isHermitian.eq,conjTranspose_conjTranspose,
      Matrix.mul_assoc,conjTranspose_zero] using l
  rw [show A = G-1 from rfl,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_eq_zero] at y
  obtain ⟨W,m,_⟩ := QuantumCommon.orthogonalSection V
  calc
    _ = (G*(V * W * V)).trace := by rw [m]
    _ = (V * G * V * W).trace := by
      rw [← Matrix.mul_assoc,trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    _ = V.trace := by rw [y,← trace_mul_cycle,m]

theorem strict_case (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (hv : V.PosSemidef)
    (g : G.PosSemidef) (h : H.PosSemidef) (_p : 0 < s) (q : s < 1)
    (n : InteriorTest X Y U V β s)
    (b : Limited X Y (U+V) V G H (character β) s P)
    (u : P ≤ (G*V).trace.re + (H*V).trace.re) :
    P ≤ (G*U).trace.re + (H*V).trace.re := by
  by_contra! w
  obtain ⟨d,hd,hd',a,c⟩ := choose_mixture (Complex.nonneg_iff.mp (trace_product g hu)).1
    (Complex.nonneg_iff.mp (trace_product h hv)).1 w u
  rw [← mixture_trace] at a c
  let t := ((G*blend d U V).trace.re+(H*V).trace.re)⁻¹
  have t₀ : 0 < t := inv_pos.mpr a
  have t₁ : 1 < t*P := by rw [show t = ((G*blend d U V).trace.re+(H*V).trace.re)⁻¹ from rfl,lt_inv_mul_iff₀ a,mul_one]; exact c
  have f := rescale hx hy g h q t₀.le b
  apply n d hd hd' (t • G) (t • H) (g.smul t₀.le) (h.smul t₀.le)
  · rw [scalar_trace,scalar_trace,← mul_add,show t = ((G*blend d U V).trace.re+(H*V).trace.re)⁻¹ from rfl,inv_mul_cancel₀ a.ne']
  intro R fr card x y v w K l m z i j xh yh ne e tp k r
  exact (mul_le_mul_of_nonneg_left t₁.le j.le).trans
    (f R card x y v w K l m z i j xh yh ne e tp k r)

end FlagPowers
