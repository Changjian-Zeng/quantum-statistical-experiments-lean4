import QuantumCommon.IndexCircle

/-! Amplification removes the auxiliary dimension even when it depends
on the initial block. The same auxiliary must be returned as a product. -/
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

theorem indexCircle_fixed (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hd : ∀ j, IsQuantumState (D j)) (hc : IndexCommon D)
    (h : IndexCircle X Y L U P Q) (ht : fixedBlocks X Y D n m) :
    L.trace.re ^ n ≤ U.trace.re ^ m := by
  obtain ⟨C,hp,he,hc⟩ := hc
  exact indexOrder_strip (Complex.nonneg_iff.mp h.1.trace_nonneg).1
    (Complex.nonneg_iff.mp h.2.1.trace_nonneg).1 he
    (Complex.nonneg_iff.mp (PosSemidef.one : (1 : Sq K).PosSemidef).trace_nonneg).1
    (fun k => indexCircle_loss hx hy hd hp hc h (indexOrder_repeat hx hy ht k))

theorem indexCircle_block (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (ht : indexCovered X Y n m) :
    L.trace.re ^ n ≤ U.trace.re ^ m := by
  rcases ht with ht | ⟨K,f,d,D,hd,hc,ht⟩
  · let D : τ → Sq Unit := fun _ => 1
    have hd : ∀ i, IsQuantumState (D i) := fun _ => ⟨PosSemidef.one,by simp [D]⟩
    have hc : IndexCommon D := ⟨1,PosSemidef.one,by simp,fun i => by
      rw [show D i = 1 from rfl,sub_self]; exact PosSemidef.zero⟩
    exact indexCircle_fixed hx hy hd hc h (exact_kron ht (exact_id D))
  · exact indexCircle_fixed hx hy hd hc h ht

theorem indexCircle_rate (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (ha : 0 < L.trace.re)
    (hb : 0 < U.trace.re) (hc : U.trace.re < 1)
    (hf : ∀ k l, F k l → indexCovered X Y k l) :
    Real.log L.trace.re / Real.log U.trace.re ∈ upperBounds (eventualRates F) := by
  have h' := mean_log_upper (F := F) (b := L.trace.re⁻¹) ((one_lt_inv₀ hb).mpr hc)
    (fun k l t => by
      rw [inv_pow,inv_pow]
      exact (inv_le_inv₀ (pow_pos hb l) (pow_pos ha k)).mpr (indexCircle_block hx hy h (hf k l t)))
  rwa [Real.log_inv,Real.log_inv,neg_div_neg_eq] at h'

theorem indexCircle_strict (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (hb : 0 < U.trace.re)
    (hc : U.trace.re < 1) (ha : U.trace.re < L.trace.re)
    (hf : ∀ k l, F k l → indexCovered X Y k l) (hr : IsLUB (eventualRates F) r) :
    r < 1 := by
  apply lt_of_le_of_lt (hr.2 (indexCircle_rate hx hy h (hb.trans ha) hb hc hf))
  rw [div_lt_iff_of_neg (Real.log_neg hb hc),one_mul]
  exact Real.log_lt_log hb ha

end QuantumCommon
