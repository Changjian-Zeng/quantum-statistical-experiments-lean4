import QuantumCommon.OrderSource

/-! A common source preparation may be a genuine quantum substate.
The same positive map acts on both auxiliary rows, provided the joint
comparison used one common map. No classical structure is assumed. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
  {A B : Sq I} {C D : Sq J} {K L : Sq κ} {W : Sq J} {x y : ℝ}

theorem source_common_positive (hw : IsQuantumState W)
    (hC : (C - (x:ℂ) • W).PosSemidef) (hD : (D - (y:ℂ) • W).PosSemidef)
    (hk : K.PosSemidef) (hl : L.PosSemidef)
    (h : PositiveExact (binaryRows (C ⊗ₖ K) (D ⊗ₖ L)) (binaryRows (A ⊗ₖ K) (B ⊗ₖ L))) :
    ∃ T : PositiveTP κ (I × κ),
      (A ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef ∧
      (B ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef := by
  obtain ⟨Φ,hΦ⟩ := h
  let P : PositiveTP κ (J × κ) := prepend_state W hw
  refine ⟨⟨Φ.act.comp P.act, fun U hU => Φ.positive _ (P.positive U hU),
    fun U => (Φ.trace_eq _).trans (P.trace_eq U)⟩,?_,?_⟩
  · exact common_push hw Φ (hΦ 0) hk hC
  · exact common_push hw Φ (hΦ 1) hl hD

variable [DecidableEq I] [DecidableEq J] [DecidableEq κ] {n m : ℕ}

theorem source_common_general {W : Sq (IxPow J n)} (hw : IsQuantumState W)
    (hC : (tpow C n - (x:ℂ) • W).PosSemidef) (hD : (tpow D n - (y:ℂ) • W).PosSemidef)
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : fixedBlocks (binaryRows C D) (binaryRows A B) (binaryRows K L) n m) :
    ∃ T : PositiveTP κ (IxPow I m × κ),
      (tpow A m ⊗ₖ K - (x:ℂ) • T.act K).PosSemidef ∧
      (tpow B m ⊗ₖ L - (y:ℂ) • T.act L).PosSemidef :=
  source_common_positive hw hC hD hk.1 hl.1 (exact_positive (kept_word_iff.mpr h))

end QuantumCommon