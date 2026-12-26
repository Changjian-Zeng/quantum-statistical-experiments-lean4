import SlopeLimit

noncomputable section
namespace FlagSlopes
open Matrix QuantumFlags FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1300000

variable {I O R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype R] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem trace_abs_difference (hu : U.PosSemidef) (hv : V.PosSemidef) :
    (CFC.abs (U-V)).trace.re ≤ U.trace.re + V.trace.re := by
  have h := hu.isHermitian.sub hv.isHermitian
  let F : Matrix O O ℂ := h.eigenvectorUnitary
  let d := h.eigenvalues
  let D := diagonal fun i => (d i : ℂ)
  let P := diagonal fun i => ((|d i|:ℝ): ℂ)
  have adj : F * Fᴴ = 1 := Unitary.mul_star_self_of_mem h.eigenvectorUnitary.2
  have unit : Fᴴ * F = 1 := Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2
  have spec : U-V = F * D * Fᴴ := by
    have a := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at a
    exact a
  have pd : P * P = D * D := by
    simp only [P,D,diagonal_mul_diagonal,← Complex.ofReal_mul,abs_mul_abs_self]
  have ab : CFC.abs (U-V) = F * P * Fᴴ := by
    rw [CFC.abs]
    refine CFC.sqrt_unique ?_ ((PosSemidef.mul_mul_conjTranspose_same ?_ F).nonneg)
    · rw [Matrix.star_eq_conjTranspose,h.eq,spec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Fᴴ F,← Matrix.mul_assoc Fᴴ F,unit,one_mul,one_mul,
        ← Matrix.mul_assoc P P,← Matrix.mul_assoc D D,pd]
    exact posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast abs_nonneg (d i)
  have t (A : Matrix O O ℂ) : (Fᴴ * A * F).trace.re = A.trace.re := by
    rw [trace_mul_cycle,adj,one_mul]
  have b : Fᴴ * U * F - Fᴴ * V * F = D := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub,spec]
    simp only [Matrix.mul_assoc,unit,Matrix.mul_one,← Matrix.mul_assoc Fᴴ F,Matrix.one_mul]
  rw [ab,trace_mul_cycle,unit,one_mul,← t U,← t V]
  simp only [P,Matrix.trace,diag,Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have a := congrArg (fun M : Matrix O O ℂ => (M i i).re) b
  simp only [Matrix.sub_apply,Complex.sub_re,D,diagonal_apply_eq,Complex.ofReal_re] at a
  have x := (Complex.nonneg_iff.mp ((hu.conjTranspose_mul_mul_same F).diag_nonneg (i := i))).1
  have y := (Complex.nonneg_iff.mp ((hv.conjTranspose_mul_mul_same F).diag_nonneg (i := i))).1
  simp only [diagonal_apply_eq,Complex.ofReal_re]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def applyFamily (K : R → Matrix O I ℂ) (X : Matrix I I ℂ) :=
  ∑ r, K r * X * (K r)ᴴ

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem family_pos (K : R → Matrix O I ℂ) (hx : X.PosSemidef) :
    (applyFamily K X).PosSemidef :=
  (Finset.sum_nonneg fun r _ => (hx.mul_mul_conjTranspose_same (K r)).nonneg).posSemidef

omit [DecidableEq O] in
theorem family_trace (K : R → Matrix O I ℂ) (h : ∑ r, (K r)ᴴ * K r = 1)
    (X : Matrix I I ℂ) : (applyFamily K X).trace = X.trace := by
  rw [applyFamily,trace_sum]
  simp only [trace_mul_cycle _ X,← trace_sum,← Matrix.sum_mul,h,one_mul]

theorem family_distance (K : R → Matrix O I ℂ) (h : ∑ r, (K r)ᴴ * K r = 1)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : X.trace = Y.trace) :
    (CFC.abs (applyFamily K X - applyFamily K Y)).trace.re / 2 ≤
    (CFC.abs (X-Y)).trace.re / 2 := by
  obtain ⟨A,B,d,ha,hb,ta,tb⟩ := trace_parts (X-Y) (hx.isHermitian.sub hy.isHermitian)
    (by rw [trace_sub,e,sub_self])
  have diff (M N : Matrix I I ℂ) :
      applyFamily K M - applyFamily K N = applyFamily K (M-N) := by
    simp only [applyFamily,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [diff,d,← diff,← d]
  have t := trace_abs_difference (family_pos K ha) (family_pos K hb)
  rw [family_trace K h,family_trace K h,ta,tb] at t
  linarith only [t]

end FlagSlopes
