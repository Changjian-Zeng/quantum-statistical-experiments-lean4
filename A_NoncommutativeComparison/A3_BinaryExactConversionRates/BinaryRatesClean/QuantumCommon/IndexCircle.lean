import QuantumCommon.IndexAverage
import QuantumCommon.IndexDegreeCircleAux
import QuantumCommon.IndexEntireFrameSandwich
import QuantumCommon.IndexOrderPower
import QuantumCommon.IndexCovered

/-! A finite, one-sided certificate. No boundary factorization theorem
is assumed. All comparison hypotheses concern individual points. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {K : Type} [Fintype K] [DecidableEq K] {D : τ → Sq K}
    {L : Sq I} {U : Sq J} {P : I → I → Polynomial ℂ} {Q : J → J → Polynomial ℂ}
    {C : Sq K} {n m : ℕ}

def IndexCircle (X : τ → Sq I) (Y : τ → Sq J)
    (L : Sq I) (U : Sq J) (P : I → I → Polynomial ℂ) (Q : J → J → Polynomial ℂ) : Prop :=
  L.PosSemidef ∧ U.PosSemidef ∧ indexDegree_evalMat P 0 = 1 ∧ indexDegree_evalMat Q 0 = 1 ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ i l M N, IndexPath X i l M ∧ IndexPath Y i l N ∧
      (M - (indexDegree_evalMat P z)ᴴ * L * indexDegree_evalMat P z).PosSemidef ∧
      (U - (indexDegree_evalMat Q z)ᴴ * N * indexDegree_evalMat Q z).PosSemidef

omit [DecidableEq I] in
theorem indexCircle_congruence (W L : Sq I) (C : Sq K) (n : ℕ) :
    (tensorPowerMat W n ⊗ₖ (1 : Sq K))ᴴ * (tensorPowerMat L n ⊗ₖ C) *
    (tensorPowerMat W n ⊗ₖ (1 : Sq K)) = tensorPowerMat (Wᴴ * L * W) n ⊗ₖ C := by
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,tensorPowerMat_conjTranspose,tensorPowerMat_mul]

theorem indexCircle_point (hx : ∀ j, IsQuantumState (X j))
    (hy : ∀ j, IsQuantumState (Y j)) (hd : ∀ j, IsQuantumState (D j))
    (hc : C.PosSemidef) (hC : ∀ j, (D j - C).PosSemidef)
    (h : IndexCircle X Y L U P Q) (T : CPTPMap ((Fin n → I) × K) ((Fin m → J) × K))
    (ht : ∀ j, T.apply (tensorPowerMat (X j) n ⊗ₖ D j) = tensorPowerMat (Y j) m ⊗ₖ D j)
    (z : ℂ) (hz : ‖z‖ = 1) :
    let R := tensorPowerMat (indexDegree_evalMat P z) n ⊗ₖ (1 : Sq K)
    let S := tensorPowerMat (indexDegree_evalMat Q z) m ⊗ₖ (1 : Sq K)
    (tensorPowerMat U m ⊗ₖ (1 : Sq K) -
      Sᴴ * T.apply (Rᴴ * (tensorPowerMat L n ⊗ₖ C) * R) * S).PosSemidef := by
  obtain ⟨hl,_,_,_,h⟩ := h
  obtain ⟨j,p,A,B,ha,hb,hL,hU⟩ := h z hz
  have he := indexPath_aux_sandwich hx hy hd hc hC ha hb T ht
  have hf := hl.conjTranspose_mul_mul_same (indexDegree_evalMat P z)
  have hg := indexOrder_kron_mono (tensorPowerMat_posSemidef hf n) hc
    (indexOrder_tensor_mono hf hL n) (show (C-C).PosSemidef by rw [sub_self]; exact PosSemidef.zero)
  have hh := T.apply_posSemidef hg
  rw [T.apply_sub] at hh
  have hi := he.add hh
  rw [sub_add_sub_cancel] at hi
  have hj := hi.conjTranspose_mul_mul_same
    (tensorPowerMat (indexDegree_evalMat Q z) m ⊗ₖ (1 : Sq K))
  rw [Matrix.mul_sub, Matrix.sub_mul, indexCircle_congruence] at hj
  have hk := (indexPath_result_psd hb (hy j).1).conjTranspose_mul_mul_same (indexDegree_evalMat Q z)
  have hv := indexOrder_kron_mono (tensorPowerMat_posSemidef hk m)
    (PosSemidef.one : (1 : Sq K).PosSemidef) (indexOrder_tensor_mono hk hU m)
    (show ((1:Sq K)-1).PosSemidef by rw [sub_self]; exact PosSemidef.zero)
  dsimp only
  rw [indexCircle_congruence]
  simpa only [sub_add_sub_cancel] using hv.add hj

theorem indexCircle_loss (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hd : ∀ j, IsQuantumState (D j)) (hc : C.PosSemidef) (hC : ∀ j, (D j - C).PosSemidef)
    (h : IndexCircle X Y L U P Q) (ht : fixedBlocks X Y D n m) :
    L.trace.re ^ n * C.trace.re ≤ U.trace.re ^ m * (1 : Sq K).trace.re := by
  obtain ⟨Z,f,a,z,hz,he⟩ :=
    indexDegree_circle_aux P Q h.2.2.1 h.2.2.2.1 n m K
  obtain ⟨T,hT⟩ := ht
  have v := indexAverage_trace (U := tensorPowerMat U m ⊗ₖ (1 : Sq K)) T
    ((tensorPowerMat_posSemidef h.1 n).kronecker hc)
    (fun t => tensorPowerMat (indexDegree_evalMat P (z t)) n ⊗ₖ (1 : Sq K))
    (fun t => tensorPowerMat (indexDegree_evalMat Q (z t)) m ⊗ₖ (1 : Sq K)) he
    (fun t => indexCircle_point hx hy hd hc hC h T hT (z t) (hz t))
  have re {I : Type} [Fintype I] {A : Sq I} (ha : A.PosSemidef) :
      A.trace = (A.trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp ha.trace_nonneg).2.symm
  rwa [trace_kronecker,trace_kronecker,tensorPowerMat_trace,tensorPowerMat_trace,
    re h.1,re h.2.1,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at v

end QuantumCommon
