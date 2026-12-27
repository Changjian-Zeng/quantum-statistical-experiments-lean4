import CtMartMain
import CtSplit
import CtResetData

namespace CentralTargetRates
open Matrix QCert Finset QuantumCommon
open scoped Classical
variable {T D J : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
    [Fintype J] [DecidableEq J] {m k : ℕ} {Y : T → Sq J} {B : D → Sq J} {σ : Sq J}
    {γ ε p : ℝ} {z π : T → D → ℝ} {ρ : T → D → Sq J} {V : T → Sq J}
local notation "U" => Fin k → D
local notation "W" => Fin m → D
local notation "Tag" => Unit ⊕ T
local notation "H" => Unit ⊕ Fin k

omit [DecidableEq D] [Fintype T] [DecidableEq T] in
theorem prep_condition (h : SlotPrep Y B σ γ ε p z π ρ V) (i : T)
    (A : Set D) (ha : ∀ a, a ∈ A ↔ B a * Y i ≠ 0) :
    (∀ x, (if x ∈ A then z i x else 0) = π i x * ∑ a, (if a ∈ A then z i a else 0)) ∧
    (∀ x ∈ A, z i x ≤ π i x) ∧ (∑ a, if a ∉ A then z i a else 0) ≤ ε := by
  obtain ⟨s,_,hs,he⟩ := h.normed i
  have hh (a : D) : (if a ∈ A then z i a else 0) = π i a * s := by
    split
    next hx => rw [he a ((ha _).mp hx),mul_comm]
    next hx => rw [h.off i a (not_ne_iff.mp (mt (ha a).mpr hx)),zero_mul]
  refine ⟨?_,?_,?_⟩
  · simp only [hh,← sum_mul,h.sum,one_mul,implies_true]
  · intro x hx
    rw [he x ((ha _).mp hx)]
    exact mul_le_of_le_one_left (h.nonneg i x) hs
  · simpa only [ha,not_ne_iff] using h.loss i

omit [Fintype T] [DecidableEq T] in
theorem prep_failure (h : SlotPrep Y B σ γ ε p z π ρ V) (i : T)
    (A : Set D) (ha : ∀ a, a ∈ A ↔ B a * Y i ≠ 0) :
    1 - (∑ w : W, if MainWord A k w then law (z i) m w else 0) ≤
      (2:ℝ)^m * ε^(m-k) :=
  main_failure (z i) (fun a => (h.mass i a).le) (h.total i) A (prep_condition h i A ha).2.2

theorem tail_main_bound (q : D → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1)
    (A : Set D) (R : W → Fin k ↪o Fin m) (u : U) :
    TailMass q A R u ≤ 1 - (∑ w : W, if MainWord A k w then law q m w else 0) := by
  rw [le_sub_iff_add_le,← sum_add_distrib,← law_sum q m hs]
  refine sum_le_sum fun w _ => ?_
  by_cases hm : MainWord A k w
  · simp [hm]
  · simp only [hm,not_false_eq_true,true_and,ite_false,add_zero]
    split
    · exact le_rfl
    · exact law_nonneg q m hq w

end CentralTargetRates
