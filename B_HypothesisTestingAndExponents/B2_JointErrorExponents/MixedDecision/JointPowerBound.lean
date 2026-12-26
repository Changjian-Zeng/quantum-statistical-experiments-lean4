import ExponentialPairs

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped ComplexOrder MatrixOrder
open ZeroInterDuality (matPosRpow isPSD_matPosRpow)

variable {d : ℕ} {P Q : Mat (Fin d)} {v : Fin d → ℂ} {a b s : ℝ}

theorem eigen_support (h : P.IsHermitian) (e : P *ᵥ v = (a : ℂ) • v) (i : Fin d)
    (hi : (h.eigenvectorUnitary.valᴴ *ᵥ v) i ≠ 0) : h.eigenvalues i = a := by
  let U := h.eigenvectorUnitary.val
  let D := diagonal (fun j => (h.eigenvalues j : ℂ))
  have l : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have f : Uᴴ * P = D * Uᴴ := by
    have p : P = U*D*Uᴴ := h.spectral_theorem
    rw [p,← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.one_mul]
  have g := congrArg (fun x => Uᴴ *ᵥ x) e
  simp only [mulVec_mulVec,f,Matrix.mulVec_smul] at g
  rw [← mulVec_mulVec] at g
  have t := congrFun g i
  rw [show D = diagonal (fun j => (h.eigenvalues j : ℂ)) from rfl,
    mulVec_diagonal, Pi.smul_apply,smul_eq_mul] at t
  exact Complex.ofReal_injective (mul_right_cancel₀ hi t)

theorem positive_power_eigen (h : P.IsHermitian) (e : P *ᵥ v = (a : ℂ) • v)
    (ha : 0 < a) (s : ℝ) : matPosRpow P s *ᵥ v = ((a^s : ℝ) : ℂ) • v := by
  let U := h.eigenvectorUnitary.val
  let D := diagonal (fun i => ((if 0 < h.eigenvalues i then h.eigenvalues i ^ s else 0 : ℝ) : ℂ))
  have r : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have f : D *ᵥ (Uᴴ *ᵥ v) = ((a^s : ℝ) : ℂ) • (Uᴴ *ᵥ v) := by
    funext i
    unfold D
    rw [mulVec_diagonal, Pi.smul_apply,smul_eq_mul]
    by_cases hz : (Uᴴ *ᵥ v) i = 0
    · rw [hz,mul_zero,mul_zero]
    rw [eigen_support h e i hz,ite_eq_left ha]
  rw [matPosRpow,dite_eq_left h]
  change (U * D * Uᴴ) *ᵥ v = _
  rw [← mulVec_mulVec, ← mulVec_mulVec,f,Matrix.mulVec_smul,mulVec_mulVec,r,one_mulVec]

theorem positive_eigen_le_trace (h : P.PosSemidef) (hv : v ≠ 0)
    (e : P *ᵥ v = (a : ℂ) • v) : a ≤ P.trace.re := by
  let U := h.isHermitian.eigenvectorUnitary.val
  have l : Uᴴ * U = 1 := h.isHermitian.eigenvectorUnitary.property.1
  have r : U * Uᴴ = 1 := h.isHermitian.eigenvectorUnitary.property.2
  have g : Uᴴ *ᵥ v ≠ 0 := by
    intro t
    apply hv
    simpa only [mulVec_mulVec,r,one_mulVec,mulVec_zero] using congrArg (fun x => U *ᵥ x) t
  obtain ⟨i,hi⟩ := Function.ne_iff.mp g
  have t := eigen_support h.isHermitian e i hi
  have eq : P.trace.re = ∑ j, h.isHermitian.eigenvalues j := by
    have p : P = U * diagonal (fun j => (h.isHermitian.eigenvalues j : ℂ)) * Uᴴ :=
      h.isHermitian.spectral_theorem
    have k := congrArg Matrix.trace p
    rw [trace_mul_cycle,l,Matrix.one_mul,trace_diagonal] at k
    rw [k, Complex.re_sum]
    simp
  rw [eq,← t]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem common_power_le (hp : P.PosSemidef) (hq : Q.PosSemidef) (hv : v ≠ 0)
    (e : P *ᵥ v = (a : ℂ) • v) (f : Q *ᵥ v = (b : ℂ) • v)
    (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    a ^ s * b ^ (1-s) ≤ firstPower P Q s := by
  let X := matPosRpow P (s/2)
  let Y := matPosRpow Q ((1-s)/2)
  have x : Xᴴ = X := (isPSD_matPosRpow hp.isHermitian _).1.eq
  have y : Yᴴ = Y := (isPSD_matPosRpow hq.isHermitian _).1.eq
  have ev : X *ᵥ v = ((a^(s/2) : ℝ) : ℂ) • v :=
    positive_power_eigen hp.isHermitian e ha _
  have fv : Y *ᵥ v = ((b^((1-s)/2) : ℝ) : ℂ) • v :=
    positive_power_eigen hq.isHermitian f hb _
  rw [first_as_second hp.isHermitian hq.isHermitian, second_trace]
  apply positive_eigen_le_trace (Matrix.posSemidef_self_mul_conjTranspose (X*Y)) hv
  rw [conjTranspose_mul,x,y]
  simp only [← mulVec_mulVec, Matrix.mulVec_smul, ev, fv, smul_smul, ← Complex.ofReal_mul]
  rw [show a^(s/2) * b^((1-s)/2) * (b^((1-s)/2) * a^(s/2)) =
      (a^(s/2)*a^(s/2)) * (b^((1-s)/2)*b^((1-s)/2)) by ring,
    ← Real.rpow_add ha,← Real.rpow_add hb,add_halves,add_halves]

end MultipleDecisions
