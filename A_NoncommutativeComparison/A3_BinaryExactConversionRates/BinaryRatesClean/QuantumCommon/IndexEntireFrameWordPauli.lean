import QuantumCommon.IndexEntireFrameWordAux
import QuantumCommon.IndexEntireFrameSeparation

/-! The obstruction to transposition persists with every returned auxiliary
family having a common support, in either direction. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1700000

variable {I K τ : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {X : τ → Sq I} {D : τ → Sq K}

omit [Fintype I] in
private theorem index_scalar_tensor (c : ℂ) (n : ℕ) :
    tensorPowerMat (c • (1 : Sq I)) n = c ^ n • (1 : Sq (Fin n → I)) := by
  rw [← tensorPowerMat_one]
  ext x y
  simp only [tensorPowerMat_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem index_transpose_fixed_trace (u i j k : τ) {c : ℂ} (hc : c ≠ 0)
    (hu : X u = c • (1 : Sq I)) (hx : ∀ t, (X t).PosDef)
    (hd : ∀ t, IsQuantumState (D t)) (hs : ∀ s t, supportedIn (D s) (D t))
    {n : ℕ} (h : fixedBlocks X (fun t => (X t)ᵀ) D n n) :
    (X i * X j * X k).trace ^ n = (X k * X j * X i).trace ^ n := by
  obtain ⟨H,f,d,a,Z,hz,_,_,dz,zd,_,_⟩ := index_support_frame u hd hs
  obtain ⟨T,hT⟩ := frame_aux_change zd dz h
  let A := fun t => tensorPowerMat (X t) n
  have he (t : τ) : T.apply (A t ⊗ₖ Z t) = (A t)ᵀ ⊗ₖ Z t := hT t
  have h1 : T.apply (1 ⊗ₖ Z u) = 1 ⊗ₖ Z u := by
    have e := he u
    rw [show A u = c^n • 1 by unfold A; rw [hu,index_scalar_tensor], transpose_smul,
      transpose_one, smul_kronecker, T.apply_smul] at e
    exact smul_right_injective _ (pow_ne_zero n hc) e
  have hA (t : τ) : (A t).PosDef := tensorPowerMat_posDef (hx t) n
  have e := index_word_faithful (X := A) (Y := fun t => (A t)ᵀ) u hA
    (fun t => (hA t).transpose) hz (U := 1) (V := 1) (W := 1)
    isHermitian_one isHermitian_one isHermitian_one (Matrix.one_mul _) (Matrix.one_mul _)
    (by intro t; rw [← transpose_mul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_one,trace_transpose]) T
    (by simpa only [Matrix.one_mul] using h1)
    (by simpa only [Matrix.one_mul, Matrix.mul_one] using he) [i,j,k]
  simpa only [indexWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil, Matrix.one_mul,
    Matrix.mul_one, ← transpose_mul, trace_transpose, A, tensorPowerMat_mul, tensorPowerMat_trace,
    Matrix.mul_assoc] using e

theorem indexPauli_no_fixed {D : Fin 4 → Sq K} (hd : ∀ t, IsQuantumState (D t))
    (hs : ∀ s t, supportedIn (D s) (D t)) {n : ℕ} (hn : 0 < n) :
    ¬ fixedBlocks indexPauli (fun j => (indexPauli j)ᵀ) D n n ∧
    ¬ fixedBlocks (fun j => (indexPauli j)ᵀ) indexPauli D n n := by
  have hne : (indexPauli 1 * indexPauli 2 * indexPauli 3).trace ^ n ≠
      (indexPauli 3 * indexPauli 2 * indexPauli 1).trace ^ n := by
    rw [indexPauli_trace.1, indexPauli_trace.2]
    exact index_orientation_distinct hn
  refine ⟨fun h => hne (index_transpose_fixed_trace 0 1 2 3 (c := 1/2) (by norm_num) rfl
    (fun t => (indexPauli_state t).1) hd hs h), fun h => ?_⟩
  have hu : (indexPauli 0)ᵀ = (1/2 : ℂ) • (1 : Sq (Fin 2)) := by
    rw [show indexPauli 0 = (1/2 : ℂ) • (1 : Sq (Fin 2)) by rfl, transpose_smul, transpose_one]
  have e := index_transpose_fixed_trace (X := fun t => (indexPauli t)ᵀ)
    0 1 2 3 (c := 1/2) (by norm_num) hu (fun t => (indexPauli_transpose_state t).1)
    hd hs (n := n) (by simpa only [transpose_transpose] using h)
  apply hne
  simpa only [← transpose_mul, trace_transpose, Matrix.mul_assoc] using e.symm

theorem indexPauli_no_larger_fixed {D : Fin 4 → Sq K} (hd : ∀ t, IsQuantumState (D t))
    (hs : ∀ s t, supportedIn (D s) (D t)) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    ¬ fixedBlocks indexPauli (fun j => (indexPauli j)ᵀ) D n m ∧
    ¬ fixedBlocks (fun j => (indexPauli j)ᵀ) indexPauli D n m := by
  have hx := fun i => (indexPauli_state i).2
  have hy := fun i => (indexPauli_transpose_state i).2
  exact ⟨fun h => (indexPauli_no_fixed hd hs hn).1 ((fixed_stable _ _ _ hx hy).down h hm),
    fun h => (indexPauli_no_fixed hd hs hn).2 ((fixed_stable _ _ _ hy hx).down h hm)⟩

end QuantumCommon
