import NobDegTruncate
import NobDegBessel
import NobDegMul

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {m g : ℕ}

theorem local_expansion {A : Sq (Fin m → D)} (ha : A ∈ degreeSpace D m g) (hn : ‖A‖ ≤ 1) :
    ∃ B : ∀ s : SlotSets m g, Sq (s.val → D),
      (∑ s : SlotSets m g, slotEmbed s.val (B s)) = A ∧ ∀ s, ‖B s‖ ≤ (Fintype.card D:ℝ)^g := by
  obtain ⟨U,o,ho,hu,hU⟩ := normalized_unitaries D
  obtain ⟨c,hc⟩ := word_span U hU A
  have hzero (w : Fin m → D × D) (hw : g < (activeSlots o w).card) :
      c w • wordSystem U w = 0 := by
    have hz := word_zero_high U o ho hU ha w hw
    rw [← hc,word_coeff U hU] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (by positivity),zero_smul]
  let B (s : SlotSets m g) : Sq (s.val → D) :=
    ∑ w with activeSlots o w = s.val, c w • wordSystem U (fun j : s.val => w j.val)
  refine ⟨B,?_,?_⟩
  · refine Eq.trans ?_ ((sum_active o g (fun w => c w • wordSystem U w) hzero).trans hc)
    apply Finset.sum_congr rfl
    intro s _
    unfold B
    rw [slotEmbed_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [slotEmbed_smul,word_embeds U o ho _ w (Finset.mem_filter.mp hw).2.le]
  intro s
  have hbound : (Fintype.card D:ℝ)^s.val.card ≤ (Fintype.card D:ℝ)^g :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Fintype.card D from Fintype.card_pos)) s.property
  apply le_trans _ hbound
  apply word_fiber_bound (J := s.val) U hu c (fun w j => w j.val)
    (univ.filter (fun w => activeSlots o w = s.val)) (word_bessel U hU c A hc hn)
      (by positivity)
  have hh := Nat.cast_le (α := ℝ) |>.mpr (active_fiber o s.val)
  push_cast at hh
  exact hh

end NonorthogonalBalancing
