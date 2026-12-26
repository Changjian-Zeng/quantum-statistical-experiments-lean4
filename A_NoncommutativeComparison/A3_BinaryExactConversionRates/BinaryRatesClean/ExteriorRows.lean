import ProjectionFrame
import AltNonzero
import AltVanish

noncomputable section
namespace TraceStates
open JointGrid SingleSign QCert Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

variable {L : Type}

def Exterior (X : Packet L) (A : ℕ → Packet L) : Prop :=
  ∀ n, ∃ U : Matrix (words X (Fin n)).D (A n).D ℂ,
    Uᴴ * U = 1 ∧ U * Uᴴ = altMean (slotRep X (Fin n)) ∧
    Links (words X (Fin n)) (A n) U

theorem alt_links (X : Packet L) (α : Type) [Fintype α] [DecidableEq α] :
    Links (words X α) (words X α) (altMean (slotRep X α)) := by
  intro i
  rw [altMean, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.smul_mul, Matrix.mul_smul, slot_links X π i]

theorem exterior_zero (X : Packet L) :
    ∃ U : Matrix (words X (Fin 0)).D (Packet.one L).D ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = altMean (slotRep X (Fin 0)) ∧
      Links (words X (Fin 0)) (Packet.one L) U := by
  let e := Equiv.ofUnique (Fin 0 → X.D) Unit
  have p : altMean (slotRep X (Fin 0)) = 1 := by
    rw [altMean, Fintype.card_unique, Fintype.sum_unique,
      show (default : Equiv.Perm (Fin 0)) = 1 from Subsingleton.elim _ _,
      parity_one, map_one, Nat.cast_one, inv_one, one_smul, one_smul]
  refine ⟨permute e, permute_iso e, (permute_coiso e).trans p.symm, ?_⟩
  intro i
  have eq : (words X (Fin 0)).val i = 1 := by
    change (Matrix.of fun x y : Fin 0 → X.D => ∏ k, X.val i (x k) (y k)) = 1
    ext x y : 1
    simp [Matrix.one_apply, Subsingleton.elim x y]
  rw [eq, Matrix.one_mul]
  exact Matrix.mul_one _

theorem exterior_rows (X : Packet L) : ∃ A, Exterior X A ∧ EndRows X A := by
  have rows (n : ℕ) : ∃ Y : Packet L, (n = 0 → Y = Packet.one L) ∧
      ∃ U : Matrix (words X (Fin n)).D Y.D ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = altMean (slotRep X (Fin n)) ∧
        Links (words X (Fin n)) Y U := by
    by_cases h : n = 0
    · subst n
      exact ⟨Packet.one L, fun _ => rfl, exterior_zero X⟩
    obtain ⟨Y, u⟩ := projection_frame (alt_herm (slot_iso X)) (alt_idem _)
      (alt_links X (Fin n))
    exact ⟨Y, fun z => (h z).elim, u⟩
  choose A first rest using rows
  refine ⟨A, rest, first 0 rfl, ?_, ?_⟩
  · let n := Fintype.card X.D
    obtain ⟨U, _, hU, _⟩ := rest n
    by_contra h
    have : IsEmpty (A n).D := not_nonempty_iff.mp h
    apply alt_ne X (Fin n) (by simp [n])
    rw [← hU]
    ext i j : 1
    simp [Matrix.mul_apply]
  · intro n hn
    obtain ⟨U, iso, hU, _⟩ := rest n
    have h := congrArg Matrix.trace hU
    rw [trace_mul_comm, iso, trace_one, alt_vanish X (Fin n) (by simpa using hn),
      trace_zero] at h
    apply Fintype.card_eq_zero_iff.mp
    exact_mod_cast h

end TraceStates
#print axioms TraceStates.Exterior
#print axioms TraceStates.alt_links
#print axioms TraceStates.exterior_zero
#print axioms TraceStates.exterior_rows
