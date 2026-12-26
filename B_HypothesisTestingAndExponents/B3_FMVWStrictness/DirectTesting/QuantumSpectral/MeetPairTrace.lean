import QuantumSpectral.MeetPairBasis
import QuantumSpectral.MeetPairIntertwine

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {x y u v : ℝ} {G : Space 4}

theorem shortDiag_psd (hx : 0 ≤ x) (hy : 0 ≤ y) : (shortDiag x y).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [hx,hy]

theorem shortDiag_power (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    matPosRpow (shortDiag x y) p = shortDiag (x^p) (y^p) := by
  let f : Fin 4 → ℝ := ![x,y,0,0]
  have hu : (1 : Space 4)ᴴ * 1 = 1 := by simp
  have e : shortDiag x y = diagonal (fun i => (f i : ℂ)) := by
    unfold shortDiag
    congr 1
    funext i
    fin_cases i <;> simp [f]
  rw [matPosRpow_eq_of_unitary_diag (shortDiag_psd hx.le hy.le).isHermitian hu
    (mul_eq_one_comm.mp hu) f (by simpa using e),conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  unfold shortDiag
  congr 1
  funext i
  fin_cases i <;> simp [f,hx,hy]

theorem shortDiag_trace (x y : ℝ) : (shortDiag x y).trace.re = x+y := by
  simp [shortDiag,Matrix.trace,Fin.sum_univ_succ]

theorem meet_pair_factors (hg : G.PosSemidef) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ℝ)
    (comp : shortJ * matPosRpow G (-h) * shortJ = shortDiag u v) :
    ∃ Z : Space 4, tilt G (shortDiag x y) h = Z * Zᴴ ∧ Zᴴ * Z = shortDiag (x*u) (y*v) := by
  let D := shortDiag (Real.sqrt x) (Real.sqrt y)
  let T := matPosRpow G (-h/2)
  have td : Tᴴ = T := (isPSD_matPosRpow hg.isHermitian _).1.eq
  have dd : Dᴴ = D := shortDiag_adj _ _
  have dj : D * shortJ = D := by rw [shortJ_diag]; simp [D,shortDiag_mul]
  have jd : shortJ * D = D := by rw [shortJ_diag]; simp [D,shortDiag_mul]
  have t2 : T*T = matPosRpow G (-h) := by
    unfold T
    rw [matPosRpow_mul_matPosRpow hg.isHermitian, add_halves]
  have d2 : D * D = shortDiag x y := by
    unfold D
    rw [shortDiag_mul,Real.mul_self_sqrt hx,Real.mul_self_sqrt hy]
  have f : tilt G (shortDiag x y) h = T * D * (T * D)ᴴ := by
    rw [Matrix.conjTranspose_mul,dd,td,← Matrix.mul_assoc,Matrix.mul_assoc T D,d2]
    rfl
  have g : (T*D)ᴴ * (T*D) = shortDiag (x*u) (y*v) := by
    calc
      _ = D * matPosRpow G (-h) * D := by
        rw [Matrix.conjTranspose_mul,dd,td,← t2]
        simp only [Matrix.mul_assoc]
      _ = D * (shortJ * matPosRpow G (-h) * shortJ) * D := by
        rw [← Matrix.mul_assoc D,← Matrix.mul_assoc D,dj,Matrix.mul_assoc _ shortJ,jd]
      _ = _ := by
        rw [comp]
        unfold D
        rw [shortDiag_mul,shortDiag_mul,mul_right_comm _ u,mul_right_comm _ v,
          Real.mul_self_sqrt hx,Real.mul_self_sqrt hy]
  exact ⟨T * D,f,g⟩

theorem meet_pair_swap (hg : G.PosSemidef) (hx : 0 ≤ x) (hy : 0 ≤ y) (h p : ℝ)
    (comp : shortJ * matPosRpow G (-h) * shortJ = shortDiag u v) :
    (matPosRpow (tilt G (shortDiag x y) h) p).trace =
      (matPosRpow (shortDiag (x*u) (y*v)) p).trace := by
  obtain ⟨Z,f,g⟩ := meet_pair_factors hg hx hy h comp
  rw [f,meet_pair_trace_swap,g]

theorem meet_pair_trace_left (hx : 0 < x) (hy : 0 < y) (h p : ℝ) :
    (matPosRpow (tilt shortP (shortDiag x y) h) p).trace.re =
      (x*shortU h)^p + (y*shortV h)^p := by
  rw [meet_pair_swap shortP_flat.1 hx.le hy.le h p (meet_pair_left h),
    shortDiag_power (mul_pos hx (shortU_pos h)) (mul_pos hy (shortV_pos h)),shortDiag_trace]

theorem meet_pair_trace_right (hx : 0 < x) (hy : 0 < y) (h p : ℝ) :
    (matPosRpow (tilt shortQ (shortDiag x y) h) p).trace.re =
      (x*shortV h)^p + (y*shortU h)^p := by
  rw [meet_pair_swap shortQ_flat.1 hx.le hy.le h p (meet_pair_right h),
    shortDiag_power (mul_pos hx (shortV_pos h)) (mul_pos hy (shortU_pos h)),shortDiag_trace]

end QuantumSpectral

#print axioms QuantumSpectral.shortDiag_psd
#print axioms QuantumSpectral.shortDiag_power
#print axioms QuantumSpectral.shortDiag_trace
#print axioms QuantumSpectral.meet_pair_factors
#print axioms QuantumSpectral.meet_pair_swap
#print axioms QuantumSpectral.meet_pair_trace_left
#print axioms QuantumSpectral.meet_pair_trace_right
