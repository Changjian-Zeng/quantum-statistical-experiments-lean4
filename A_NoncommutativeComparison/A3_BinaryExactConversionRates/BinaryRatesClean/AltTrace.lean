import AltEntries

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix
open scoped Classical

variable {L : Type}

theorem alt_sum (X : Packet L) (p : X.D → ℂ) (k : ℕ) :
    (diagPower X p (Fin k) * altMean (slotRep X (Fin k))).trace =
      (k.factorial : ℂ)⁻¹ * ∑ x : Fin k ↪ X.D, ∏ i, p (x i) := by
  let M : Sq (Fin k → X.D) := altMean (slotRep X (Fin k))
  let t : (Fin k ↪ X.D) → (Fin k → X.D) := fun e => e
  have inj : Function.Injective t := fun _ _ h =>
    Function.Embedding.ext (fun i => congrFun h i)
  change (diagonal (fun x : Fin k → X.D => ∏ i, p (x i)) * M).trace = _
  rw [trace, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective t inj
  · intro x hx
    have ne : ¬ Function.Injective x := fun hi => hx ⟨⟨x, hi⟩, rfl⟩
    rw [diag_apply, diagonal_mul, show M x x = 0 from alt_repeat X ne x, mul_zero]
  · intro x
    have entry : M (t x) (t x) = (k.factorial : ℂ)⁻¹ := by
      have e := alt_entry X (x : Fin k → X.D)
      rw [ite_eq_left x.injective, Fintype.card_fin] at e
      exact e
    rw [diag_apply, diagonal_mul, entry, mul_comm]

end ExteriorPowers
#print axioms ExteriorPowers.alt_sum
