import ChannelRate

noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

/-- A single channel acts on the unmarked sector and preserves both private outcomes. -/
theorem mark_map {Z : Fin 2 → Sq I} {X : Fin 2 → Sq H}
    (h : Exact Z X) (p : Fin 2 → ℝ) : Exact (fcRows Z p) (fcRows X p) := by
  obtain ⟨U,hU⟩ := mean_push_channel (fcLeft H (Fin 2)) fcLeft_iso
  obtain ⟨S,hS⟩ := exact_trans h
    (show Exact X (fun i => fcLeft H (Fin 2) * X i * (fcLeft H (Fin 2))ᴴ)
      from ⟨U, fun i => hU _⟩)
  let R (i : Fin 2) := fcRight H (Fin 2) * letterState i * (fcRight H (Fin 2))ᴴ
  have hR (i : Fin 2) : IsQuantumState (R i) :=
    fcEmbed_state (V := fcRight H (Fin 2)) fcRight_iso (letter_state i)
  obtain ⟨L,hL⟩ := fcRows_extend S R hR Z p
  refine ⟨L,fun i => ?_⟩
  rw [hL,hS,fcRows_split]

/-- Read the extra registers only. The output map is common to both rows. -/
theorem mark_pre {Z : Fin 2 → Sq I} {X : Fin 2 → Sq H} {a c N : ℕ} {β : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (_hβ : 0 < β)
    (hd : Exact Z (ternary (exp (-β)) (exp (-β))))
    (hpre : Exact (fcBlock (fcBlock Z a) N) X) :
    Exact (fcBlock (fcBlock Z (a+c)) N)
      (fcRows X (fun _ => exp (-(↑(N*c) : ℝ)*β))) := by
  apply exact_trans (jdNest Z N (a+c)).1
  rw [Nat.mul_add,neg_mul,← mul_neg,exp_nat_mul]
  apply exact_trans (jdRepair_read (p := fun _ => exp (-β)) hz hd (N*a) (N*c))
  exact mark_map (exact_trans (jdNest Z N a).2 hpre) _

/-- A non-inclusion persists at every positive block length by discarding all but one copy. -/
theorem mark_noninclusion {Z : Fin 2 → Sq I} {n : ℕ} {i j : Fin 2}
    (hz : ∀ i, IsQuantumState (Z i)) (hn : 0 < n)
    (h : ¬ LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Z j).mulVecLin) :
    ¬ LinearMap.range (fcBlock Z n i).mulVecLin ≤ LinearMap.range (fcBlock Z n j).mulVecLin := by
  obtain ⟨T,hT⟩ := show Exact (fcBlock Z n) Z from
    exact_trans (discard_power Z (fun i => (hz i).2) hn) (single_copy_out Z)
  intro g
  have d := channel_range_mono T (fcBlock_state hz n i).1 (fcBlock_state hz n j).1 g
  rw [hT,hT] at d
  exact h d

end TernaryLift
#print axioms TernaryLift.mark_map
#print axioms TernaryLift.mark_pre
#print axioms TernaryLift.mark_noninclusion
