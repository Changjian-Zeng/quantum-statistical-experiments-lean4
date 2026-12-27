import CtMartSample
import CtMartBounds

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

variable {D : Type} {m k : ℕ}

theorem cut_positions (a : Unit ⊕ Fin k) :
    ∃ e : Fin k ↪ Fin (k+1), ∀ (v : Fin k → D) (z : D),
      Fin.snoc (α := fun _ => D) v z ∘ e = CutWord v z a := by
  cases a with
  | inl =>
    refine ⟨⟨Fin.castSucc,fun _ _ h => Fin.castSucc_inj.mp h⟩,fun v z => ?_⟩
    funext i
    exact Fin.snoc_castSucc _ _ _
  | inr j =>
    let e (i : Fin k) := if i = j then Fin.last k else i.castSucc
    have hi : Function.Injective e := by
      intro i l h
      by_cases h₁ : i = j <;> by_cases h₂ : l = j <;>
        simp [e,h₁,h₂,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)] at h ⊢
      exact h
    refine ⟨⟨e,hi⟩,fun v z => ?_⟩
    funext i
    change Fin.snoc (α := fun _ => D) v z (e i) = Function.update v j z i
    by_cases h : i = j <;> simp [e,h]

variable [Fintype D] [DecidableEq D]
local notation "W" => Fin k → D

theorem cut_density (q : D → ℝ) (hs : ∑ x, q x = 1) (u : W) (a : Unit ⊕ Fin k) :
    (∑ v, ∑ z, if CutWord v z a = u then law q k v * q z else 0) = law q k u := by
  obtain ⟨e,he⟩ := cut_positions (D := D) a
  have h := product_sample q hs e u
  rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => D)).sum_comp,
    Fintype.sum_prod_type,sum_comm] at h
  simpa only [Fin.snocEquiv_apply,he,law_join] using h

theorem pick_route (q : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (A : Set D) (S : (Fin m → D) → Fin (k+1) ↪o Fin m)
    (u : W) (a : Unit ⊕ Fin k) :
    (∑ v, ∑ z, Route (PickMass q A S) u a v z) ≤ m.choose (k+1) * law q k u := by
  rw [← cut_density q hs u a,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases h : CutWord v z a = u
  · simpa only [h,ite_true] using pick_bound q hq hs A S v z
  · simp only [h,ite_false,mul_zero,le_refl]

theorem pick_letters {A : Set D}
    {S : (Fin m → D) → Fin (k+1) ↪o Fin m} (hS : IsPick A S) (q : D → ℝ)
    (v : W) (z : D) (hn : PickMass q A S v z ≠ 0) (a : Unit ⊕ Fin k) :
    ∀ j, CutWord v z a j ∈ A := by
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : MainWord A k w ∧ w ∘ S w = Fin.snoc (α := fun _ => D) v z := by
    split at hw
    · assumption
    · exact (hw rfl).elim
  obtain ⟨e,he⟩ := cut_positions (D := D) a
  intro j
  rw [← he,← hh.2]
  exact hS.1 w hh.1 _

theorem scaled_route (q p : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (hp : ∀ x, 0 ≤ p x) {A : Set D}
    {S : (Fin m → D) → Fin (k+1) ↪o Fin m} (hS : IsPick A S)
    {r : ℝ} (hr : 0 ≤ r) (ha : r ≠ 0 → ∀ x ∈ A, q x ≤ p x)
    (u : W) (a : Unit ⊕ Fin k) :
    (∑ v, ∑ z, Route (fun w y => r * PickMass q A S w y) u a v z) ≤
      r * m.choose (k+1) * law p k u := by
  have ht : (∑ v, ∑ z, Route (fun w y => r * PickMass q A S w y) u a v z) =
      r * (∑ v, ∑ z, Route (PickMass q A S) u a v z) := by
    simp only [mul_sum,mul_ite,mul_zero]
  rw [ht,mul_assoc]
  by_cases h : r = 0
  · subst r
    simp
  apply mul_le_mul_of_nonneg_left _ hr
  by_cases hu : ∀ j, u j ∈ A
  · exact (pick_route q hq hs A S u a).trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => hq _) (fun j _ => ha h _ (hu j))) (by positivity))
  · have he (v : W) (z : D) : Route (PickMass q A S) u a v z = 0 := by
      dsimp only
      split
      · rename_i he
        by_contra hn
        exact hu (he ▸ pick_letters hS q v z hn a)
      · rfl
    rw [sum_eq_zero (fun v _ => sum_eq_zero (fun z _ => he v z))]
    exact mul_nonneg (by positivity) (law_nonneg _ _ hp u)

end CentralTargetRates
