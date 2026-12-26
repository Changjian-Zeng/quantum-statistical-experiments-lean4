import OrderImage

noncomputable section
namespace JointGrid
universe u
open scoped NNReal

theorem unit_finite {A : Type u} [CommSemiring A] [Algebra ℝ≥0 A] {P : A → A → Prop}
    (refl : ∀ x, P x x) (tr : ∀ {x y z}, P x y → P y z → P x z)
    (add : ∀ {x y u v}, P x y → P u v → P (x+u) (y+v)) (zero : ∀ x, P 0 x)
    (up : ∀ x, ∃ t : ℝ≥0, 0 < t ∧ P x (t • (1:A)))
    (sc : ∀ {a b : ℝ≥0}, 0 < a → 0 < b → P (a • (1:A)) (b • (1:A)) → a ≤ b)
    (x : A) : ¬ P (1+x) x := by
  intro h
  have many (n : ℕ) : P ((n:ℝ≥0) • (1:A) + x) x := by
    induction n with
    | zero => simpa using refl x
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,add_assoc]
      exact tr (add (refl _) h) ih
  obtain ⟨t,ht,tx⟩ := up x
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have le : P ((n:ℝ≥0) • (1:A)) ((n:ℝ≥0) • (1:A) + x) := by
    simpa only [add_zero] using add (refl ((n:ℝ≥0) • (1:A))) (zero x)
  exact hn.not_ge (sc (ht.trans hn) ht (tr le (tr (many n) tx)))

end JointGrid
#print axioms JointGrid.unit_finite
