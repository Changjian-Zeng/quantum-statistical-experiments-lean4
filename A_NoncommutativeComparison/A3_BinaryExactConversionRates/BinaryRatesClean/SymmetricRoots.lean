import SymmetricList

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid SingleSign CongruentForms QCert Matrix

variable {L : Type} {X : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

theorem symmetric_span (X : Packet L) (n : ℕ) :
    symColumn X.D n * (symColumn X.D n)ᴴ ∈ SlotSpan X (Fin n) := by
  rw [sym_mean]
  change (n.factorial : ℂ)⁻¹ • (∑ π : Equiv.Perm (Fin n), slotRep X (Fin n) π) ∈
    SlotSpan X (Fin n)
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro π _
  exact Submodule.subset_span ⟨π, rfl⟩

theorem symmetric_roots [Fintype L] {r : Ordinary v g} {x : X.D → ℝ}
    (m : Matches r X x) (px : ∀ i, 0 < x i) (n : ℕ) {z : (symPacket X n).D → ℝ}
    (b : Matches r (symPacket X n) z) (pz : ∀ j, 0 < z j) :
    ∃ e : (symPacket X n).D ≃ ↥(typeSet X.D n), ∀ j, z j = symList x n (e j) := by
  obtain ⟨U, e, i, _, d⟩ := compress_list m px (sym_link X n) (sym_iso X.D n)
    rfl (symmetric_span X n) b pz
  let y : (symPacket X n).D → ℝ := symList x n
  have q : diagonal (fun j => (y j : ℂ)) =
      U * diagonal (fun j => (z (e j) : ℂ)) * Uᴴ := by
    refine Eq.trans ?_ d
    change diagonal (fun j => (symList x n j : ℂ)) =
      (symColumn X.D n)ᴴ * (show Sq (Fin n → X.D) from
        diagPower X (fun j => (x j : ℂ)) (Fin n)) * symColumn X.D n
    rw [diag_tensor, ← symAct_tensor, sym_diagonal]
  have py : ∀ j, 0 < y j := symList_pos px n
  refine positive_powers_unique (D := (symPacket X n).D) (E := (symPacket X n).D)
    rfl pz py ?_
  intro k
  rw [← diagonal_trace y, q, iso_trace_power i, diagonal_trace]
  exact (Equiv.sum_comp e (fun j => (z j : ℂ) ^ (k + 1))).symm

end ExteriorPowers

#print axioms ExteriorPowers.symmetric_span
#print axioms ExteriorPowers.symmetric_roots
