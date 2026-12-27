import CtMartPick
import CtMartKernel

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

scoped notation "ActiveMask" => (fun {D : Type} {m : ℕ} (A : Set D) (w : Fin m → D) =>
  univ.filter fun j => w j ∈ A)

variable {D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}

omit [Fintype D] [DecidableEq D] in
theorem mask_product (q : D → ℝ) (A : Set D) (b : Finset (Fin m)) (w : Fin m → D) :
    (∏ j, if (j ∈ b ↔ w j ∈ A) then q (w j) else 0) =
      if ActiveMask A w = b then law q m w else 0 := by
  rw [prod_ite_zero]
  have hh : ActiveMask A w = b ↔ ∀ i ∈ univ, i ∈ b ↔ w i ∈ A := by
    constructor
    · rintro rfl i _
      simp
    · intro h
      ext i
      simpa using (h i (mem_univ i)).symm
  unfold law
  split
  · rename_i h
    simp only [hh.mpr h,ite_true]
  · rename_i h
    simp only [mt hh.mp h,ite_false]

theorem mask_pick_law (q p : D → ℝ) (A : Set D)
    (hp : ∀ x, (if x ∈ A then q x else 0) =
      p x * ∑ a, (if a ∈ A then q a else 0))
    (b : Finset (Fin m)) (e : Fin k ↪ Fin m) (he : ∀ j, e j ∈ b) (u : Fin k → D) :
    (∑ w : Fin m → D with ActiveMask A w = b, if w ∘ e = u then law q m w else 0) =
      law p k u * ∑ w : Fin m → D with ActiveMask A w = b, law q m w := by
  let r (i : Fin m) (x : D) := if (i ∈ b ↔ x ∈ A) then q x else 0
  have h (j : Fin k) (x : D) : r (e j) x = p x * ∑ a, r (e j) a := by
    simpa [r,he] using hp x
  have hx (w : Fin m → D) : (∏ j, r j (w j)) =
      if ActiveMask A w = b then law q m w else 0 := mask_product q A b w
  rw [sum_filter,sum_filter]
  have hf := fixed_sample r e u p h
  simp only [hx] at hf
  refine Eq.trans ?_ hf
  exact sum_congr rfl fun w _ => by split_ifs <;> rfl

theorem matched_pick (q p : D → ℝ) (A : Set D)
    (hp : ∀ x, (if x ∈ A then q x else 0) =
      p x * ∑ a, (if a ∈ A then q a else 0))
    {S : (Fin m → D) → Fin (k+1) ↪o Fin m} (hS : IsPick A S) (u : Fin (k+1) → D) :
    (∑ w : Fin m → D, if MainWord A k w ∧ w ∘ S w = u then law q m w else 0) =
      law p (k+1) u * ∑ w : Fin m → D, if MainWord A k w then law q m w else 0 := by
  let B := fun w : Fin m → D => ActiveMask A w
  rw [← sum_fiberwise univ B (fun w => if MainWord A k w ∧ w ∘ S w = u then law q m w else 0),
    ← sum_fiberwise univ B (fun w => if MainWord A k w then law q m w else 0),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : ∃ w : Fin m → D, B w = b ∧ MainWord A k w
  · obtain ⟨w,rfl,hw⟩ := h
    have hb (v : Fin m → D) (hv : B v = B w) : MainWord A k v ∧ S v = S w := by
      refine ⟨?_,hS.2 v w ?_⟩
      · change k+1 ≤ (B v).card
        rw [hv]
        exact hw
      · intro j
        simpa [B] using (show j ∈ B v ↔ j ∈ B w from hv ▸ Iff.rfl)
    let e : Fin (k+1) ↪ Fin m := (S w).toEmbedding
    have he (j) : e j ∈ B w := mem_filter.mpr ⟨mem_univ _,hS.1 w hw j⟩
    refine Eq.trans ?_ ((mask_pick_law q p A hp (B w) e he u).trans ?_)
    · refine sum_congr rfl fun v hv => ?_
      obtain ⟨h₁,h₂⟩ := hb v (mem_filter.mp hv).2
      simp only [h₁,h₂,true_and]
      rfl
    · apply congrArg (law p (k+1) u * ·)
      refine sum_congr rfl fun v hv => ?_
      simp only [(hb v (mem_filter.mp hv).2).1,ite_true]
  · have hn (v : Fin m → D) (hv : B v = b) : ¬ MainWord A k v := fun h' => h ⟨v,hv,h'⟩
    rw [sum_eq_zero (fun v hv => by simp [hn v (mem_filter.mp hv).2]),
      sum_eq_zero (fun v hv => by simp [hn v (mem_filter.mp hv).2]),mul_zero]

end CentralTargetRates
