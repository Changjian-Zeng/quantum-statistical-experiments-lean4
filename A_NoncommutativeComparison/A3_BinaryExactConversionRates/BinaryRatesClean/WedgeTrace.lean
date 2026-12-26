import WeightCommute
import WedgeCard

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L : Type}

def wedgeList {D : Type} (x : D → ℝ) (k : ℕ) (s : WedgeIndex D k) : ℝ :=
  ∏ i ∈ s.val, x i

theorem wedge_positive {D : Type} {x : D → ℝ} (p : ∀ i, 0 < x i)
    (k : ℕ) (s : WedgeIndex D k) : 0 < wedgeList x k s :=
  Finset.prod_pos fun i _ => p i

theorem wedge_power (X : Packet L) (x : X.D → ℝ) (k n : ℕ) :
    ((altMean (slotRep X (Fin k)) * diagPower X (fun i => (x i : ℂ)) (Fin k))^(n+1)).trace =
      ∑ s : WedgeIndex X.D k, (wedgeList x k s : ℂ)^(n+1) := by
  have comm : Commute (altMean (slotRep X (Fin k)))
      (diagPower X (fun i => (x i : ℂ)) (Fin k)) :=
    (weight_commute X _ (alt_span X k)).symm
  have idem : altMean (slotRep X (Fin k)) ^ (n+1) = altMean (slotRep X (Fin k)) := by
    induction n with
    | zero => rw [pow_one]
    | succ n ih => rw [pow_succ, ih, alt_idem]
  have ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [comm.mul_pow, idem, weight_pow, Matrix.trace_mul_comm, alt_sum,
    wedge_sum (fun i => (x i : ℂ)^(n+1)) k, ← mul_assoc, inv_mul_cancel₀ ne, one_mul]
  simp only [wedgeList, Complex.ofReal_prod, Finset.prod_pow]

end ExteriorPowers

#print axioms ExteriorPowers.wedgeList
#print axioms ExteriorPowers.wedge_positive
#print axioms ExteriorPowers.wedge_power
