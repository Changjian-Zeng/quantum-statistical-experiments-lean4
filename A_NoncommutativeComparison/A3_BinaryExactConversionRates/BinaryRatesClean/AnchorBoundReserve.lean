import AnchorBoundLimit

namespace AnchorRates
open scoped NNReal
open Real

theorem reset_reserve {B : Type*} [CommSemiring B] [Algebra ℝ≥0 B]
    {R : B → B → Prop} {u : ℝ → B}
    {I : Type*} [Finite I] (p : I → ℝ) (u0 : u 0 = 1)
    (test : ∀ a b r : ℝ, 0 < r → ∀ C : ℝ≥0, 0 < C →
      (∀ i, ResetTest (p i) (exp a) (exp b) r C) →
      R (u a + C • (1 : B)) (u b + C • u r)) (k r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ≥0, R (u k + C • (1 : B)) (1 + C • u r) ∧
      R (1 + C • (1 : B)) (u (-k) + C • u r) := by
  obtain ⟨C, hc, up, lo⟩ := reset_uniform p k r hr
  let c : ℝ≥0 := ⟨C, hc.le⟩
  have cp : 0 < c := hc
  have t := test k 0 r hr c cp (by rw [exp_zero]; exact up)
  have s := test 0 (-k) r hr c cp (by rw [exp_zero]; exact lo)
  rw [u0] at t s
  exact ⟨c, t, s⟩

end AnchorRates

#print axioms AnchorRates.reset_reserve
