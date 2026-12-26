import WedgeIndex

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L : Type}

theorem exterior_card {X : Packet L} {A : ℕ → Packet L} (a : Exterior X A) (k : ℕ) :
    Fintype.card (A k).D = Fintype.card (WedgeIndex X.D k) := by
  obtain ⟨U, iso, proj, _⟩ := a k
  have unit : diagPower X (fun _ => 1) (Fin k) = 1 := by
    change diagonal (fun _ : Fin k → X.D => ∏ _ : Fin k, (1 : ℂ)) = 1
    simp
  have ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h := alt_sum X (fun _ => 1) k
  rw [unit, Matrix.one_mul, ← proj, trace_mul_comm, iso, trace_one, wedge_sum (fun _ : X.D => 1) k,
    ← mul_assoc, inv_mul_cancel₀ ne, one_mul] at h
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  exact_mod_cast h

theorem wedge_nonempty {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}
    (h : k ≤ Fintype.card D) : Nonempty (WedgeIndex D k) := by
  have le : Fintype.card (Fin k) ≤ Fintype.card D := by simpa using h
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨wedgeRange x⟩

end ExteriorPowers
#print axioms ExteriorPowers.exterior_card
#print axioms ExteriorPowers.wedge_nonempty
