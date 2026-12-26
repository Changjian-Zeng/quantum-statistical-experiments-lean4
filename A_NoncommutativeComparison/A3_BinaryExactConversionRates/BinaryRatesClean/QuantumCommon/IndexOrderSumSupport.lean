import QuantumCommon.IndexOrderSum

/-! A shared direction in one summand survives arbitrary positive
normalizations of the rows of the full auxiliary. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 600000

variable {E : Type} [Fintype E] [DecidableEq E]
    {K : E → Type} [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]

theorem indexOrder_sum_psd (P : ∀ e, Sq (K e)) (hp : ∀ e, (P e).PosSemidef) :
    (blockDiagonal' P).PosSemidef := by
  let A := fun e => CFC.sqrt (P e)
  have ha (e : E) : (A e)ᴴ * A e = P e := by
    have he : (A e).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (P e))
    rw [he.1.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hp e).nonneg
  have h := Matrix.posSemidef_conjTranspose_mul_self (blockDiagonal' A)
  rwa [blockDiagonal'_conjTranspose,← blockDiagonal'_mul,show
    (fun e => (A e)ᴴ * A e) = P from funext ha] at h

theorem indexOrder_sum_state (P : ∀ e, Sq (K e)) (hp : ∀ e, (P e).PosSemidef)
    (e : E) (he : (P e).trace ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ IsQuantumState (z • blockDiagonal' P) := by
  have hn : blockDiagonal' P ≠ 0 := by
    intro h
    have hz : P = 0 := blockDiagonal'_injective (h.trans blockDiagonal'_zero.symm)
    exact he (by rw [hz,Pi.zero_apply,trace_zero])
  have h := indexOrder_sum_psd P hp
  have ht := domain_trace_pos h hn
  obtain ⟨W,hw,eW⟩ := order_normalize h ht rfl
  have hx : ((blockDiagonal' P).trace.re : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨_,inv_ne_zero hx,?_⟩
  conv => rhs; rhs; rw [← eW]
  rwa [inv_smul_smul₀ hx]

omit [∀ e, DecidableEq (K e)] in
theorem indexOrder_sum_shared (P Q : ∀ e, Sq (K e)) (e : E) (h : SharedRange (P e) (Q e))
    {r s : ℂ} (hr : r ≠ 0) (hs : s ≠ 0) :
    SharedRange (r • blockDiagonal' P) (s • blockDiagonal' Q) := by
  obtain ⟨U,V,he,ht⟩ := shared_factor_iff.mp h
  let lift (Z : Sq (K e)) := blockDiagonal' (Pi.single e Z : ∀ i, Sq (K i))
  have act (A : ∀ i, Sq (K i)) (Z : Sq (K e)) :
      blockDiagonal' A * lift Z = lift (A e * Z) := by
    unfold lift
    rw [← blockDiagonal'_mul]
    apply congrArg blockDiagonal'
    funext i
    by_cases hi : i = e
    · subst i
      simp only [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hi]
  have tr (Z : Sq (K e)) : (lift Z).trace = Z.trace := by
    unfold lift
    rw [trace_blockDiagonal',Finset.sum_eq_single e]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,trace_zero]
    · exact fun hi => (hi (Finset.mem_univ e)).elim
  apply shared_factor_iff.mpr
  refine ⟨s • lift U,r • lift V,?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,act,Matrix.smul_mul,Matrix.mul_smul,act,he,
      smul_comm]
  · rw [Matrix.smul_mul,Matrix.mul_smul,act,trace_smul,trace_smul,tr,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero hr (mul_ne_zero hs ht)

end QuantumCommon
