import SymPacket
import SlotAction

noncomputable section
namespace TraceStates
open JointGrid CongruentForms Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1600000

variable {L : Type}

theorem sym_link (X : Packet L) (n : ℕ) :
    Links (words X (Fin n)) (symPacket X n) (symColumn X.D n) :=
  fun i => sym_range (X.val i) n

theorem sym_fixed (X : Packet L) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (symColumn X.D n)ᴴ * permute (slotPerm X π) = (symColumn X.D n)ᴴ := by
  have h : (permute (slotPerm X π))ᴴ * symColumn X.D n = symColumn X.D n := by
    rw [permute_star,permute_mul]
    ext x t : 1
    exact sym_perm π⁻¹ x t
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose h

theorem sym_mean (X : Packet L) (n : ℕ) :
    symColumn X.D n * (symColumn X.D n)ᴴ = (n.factorial : ℂ)⁻¹ •
      ∑ π : Equiv.Perm (Fin n), (show Sq (Fin n → X.D) from slotRep X (Fin n) π) := by
  let R := ∑ π : Equiv.Perm (Fin n), permute (slotPerm X π)
  have h : symColumn X.D n * ((symColumn X.D n)ᴴ * R) = R := by
    apply sym_projection
    intro x y e j
    obtain ⟨σ,rfl⟩ := word_permutation e
    unfold R
    rw [Matrix.sum_apply,Matrix.sum_apply]
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have k : (symColumn X.D n)ᴴ * R = (n.factorial : ℂ) • (symColumn X.D n)ᴴ := by
    simp only [R,Matrix.mul_sum,sym_fixed,Finset.sum_const,Finset.card_univ,
      Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
  change symColumn X.D n * (symColumn X.D n)ᴴ = (n.factorial : ℂ)⁻¹ • R
  rw [← h,k,Matrix.mul_smul,smul_smul,inv_mul_cancel₀,one_smul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

end TraceStates

#print axioms TraceStates.sym_link
#print axioms TraceStates.sym_fixed
#print axioms TraceStates.sym_mean
