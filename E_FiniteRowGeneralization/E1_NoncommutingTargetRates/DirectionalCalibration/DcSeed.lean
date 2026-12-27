import LayerRepair
import RowLists

namespace DirectionalCalibration
open QuantumCommon Matrix QCert BlockDiagMemory Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I} {Y V : T → Sq J}
local notation "Tag" => (Unit ⊕ T)

def BasisLaw (X : T → Sq I) (m : T → Tag → ℝ) : Prop :=
  (∀ i a, 0 ≤ m i a) ∧ (∀ i, ∑ a, m i a = 1) ∧ (∀ i, 0 < m i (.inl ())) ∧
  ∀ i j, m i (.inr j) ≠ 0 ↔ LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin

scoped notation "Blend" => (fun {τ : Type} [DecidableEq τ] (m : τ → (Unit ⊕ τ) → ℝ)
    (u : ℝ) (i : τ) (a : Unit ⊕ τ) =>
    (1-u) * (ite (a = Sum.inr i) (1 : ℝ) 0) + u * m i a)

omit [DecidableEq I] [DecidableEq T] in
theorem law_exists (X : T → Sq I) : ∃ m, BasisLaw X m := by
  classical
  let r : ℝ := 1 / (Fintype.card T + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  let p (i j : T) := if LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin
    then r else 0
  have h (i : T) : 0 < 1 - ∑ j, p i j := by
    have h₁ : (∑ j, p i j) ≤ Fintype.card T * r := by
      rw [← nsmul_eq_mul,← card_univ]
      exact sum_le_card_nsmul _ _ _ fun j _ => by unfold p; split <;> linarith
    have h₂ : (Fintype.card T:ℝ) * r < 1 := by
      unfold r
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨fun i => Sum.elim (fun _ => 1 - ∑ j, p i j) (p i),?_,?_,h,?_⟩
  · rintro i (_|j)
    · exact (h i).le
    · change 0 ≤ p i j
      unfold p
      split <;> linarith
  · intro i
    simp [Fintype.sum_sum_type]
  · intro i j
    simp [p,hr.ne']

omit [DecidableEq I] in
theorem blend_law {m : T → Tag → ℝ} (hm : BasisLaw X m) {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    BasisLaw X (Blend m u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i a
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (by split <;> norm_num))
      (mul_nonneg hu.1.le (hm.1 i a))
  · intro i
    dsimp only
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hm.2.1]
    simp
  · intro i
    simpa using mul_pos hu.1 (hm.2.2.1 i)
  · intro i j
    by_cases e : j = i
    · subst j
      have h := (hm.2.2.2 i i).mpr le_rfl
      have hp := (hm.1 i (.inr i)).lt_of_ne (Ne.symm h)
      exact iff_of_true (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hu.2) (by simp)) (mul_pos hu.1 hp)).ne' le_rfl
    · simpa [e,hu.1.ne'] using hm.2.2.2 i j

end DirectionalCalibration
