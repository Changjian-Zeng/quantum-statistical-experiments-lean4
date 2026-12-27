import NobDegWeyl

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

def wordSystem (U : D × D → Sq D) (w : J → D × D) : Sq (J → D) :=
  Matrix.of fun x y => ∏ j, U (w j) (x j) (y j)

theorem word_trace (U : D × D → Sq D)
    (hU : ∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0)
    (x y : J → D × D) :
    ((wordSystem U x)ᴴ * wordSystem U y).trace =
      if x = y then (Fintype.card (J → D):ℂ) else 0 := by
  have h : ((wordSystem U x)ᴴ * wordSystem U y).trace =
      ∏ j, ((U (x j))ᴴ * U (y j)).trace := by
    change ((piMat (E := fun _ : J => D) (F := fun _ => D) (fun j => U (x j)))ᴴ *
      piMat (E := fun _ : J => D) (F := fun _ => D) (fun j => U (y j))).trace = _
    rw [piMat_star,piMat_mul]
    simp only [Matrix.trace,Matrix.diag,piMat_apply,Fintype.prod_sum]
  rw [h]
  simp_rw [hU]
  by_cases he : x = y
  · subst y; simp
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem word_unitary (U : D × D → Sq D) (hu : ∀ t, (U t)ᴴ * U t = 1)
    (x : J → D × D) : (wordSystem U x)ᴴ * wordSystem U x = 1 := by
  change (piMat (E := fun _ : J => D) (F := fun _ => D) (fun j => U (x j)))ᴴ *
    piMat (E := fun _ : J => D) (F := fun _ => D) (fun j => U (x j)) = _
  rw [piMat_star,piMat_mul]
  simp_rw [hu]
  rw [piMat_one]

theorem word_coeff (U : D × D → Sq D)
    (hU : ∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0)
    (c : (J → D × D) → ℂ) (x : J → D × D) :
    ((wordSystem U x)ᴴ * ∑ y, c y • wordSystem U y).trace =
      c x * (Fintype.card (J → D):ℂ) := by
  rw [Matrix.mul_sum,Matrix.trace_sum]
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,word_trace U hU]
  simp [mul_ite]

theorem word_span [Nonempty D] (U : D × D → Sq D)
    (hU : ∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0)
    (A : Sq (J → D)) :
    ∃ c : (J → D × D) → ℂ, ∑ y, c y • wordSystem U y = A := by
  have hl : LinearIndependent ℂ (wordSystem (J := J) U) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc x
    have h := word_coeff U hU c x
    rw [hc,Matrix.mul_zero,Matrix.trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (by positivity)
  have hc : Fintype.card (J → D × D) = Module.finrank ℂ (Sq (J → D)) := by
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fun,
      Fintype.card_fun,Fintype.card_prod,mul_pow]
  let b := basisOfLinearIndependentOfCardEqFinrank hl hc
  refine ⟨fun w => b.repr A w,?_⟩
  simpa [b,coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr A

end NonorthogonalBalancing
