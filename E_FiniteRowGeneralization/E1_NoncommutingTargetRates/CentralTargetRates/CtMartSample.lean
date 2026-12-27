import CtMartMatch

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

scoped notation "PickMass" => (fun {D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}
    (q : D → ℝ) (A : Set D) (S : (Fin m → D) → Fin (k+1) ↪o Fin m)
    (v : Fin k → D) (z : D) =>
  ∑ w, ite (MainWord A k w ∧ w ∘ S w = Fin.snoc (α := fun _ => D) v z) (law q m w) 0)

variable {D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}

omit [Fintype D] [DecidableEq D] in
theorem law_join (p : D → ℝ) (v : Fin k → D) (z : D) :
    law p (k+1) (Fin.snoc (α := fun _ => D) v z) = law p k v * p z := by
  unfold law
  rw [Fin.prod_univ_castSucc]
  simp

theorem pick_density (q p : D → ℝ) (A : Set D)
    (hp : ∀ x, (if x ∈ A then q x else 0) =
      p x * ∑ a, (if a ∈ A then q a else 0))
    {S : (Fin m → D) → Fin (k+1) ↪o Fin m} (hS : IsPick A S)
    (v : Fin k → D) (z : D) :
    PickMass q A S v z = (∑ w : Fin m → D, if MainWord A k w then law q m w else 0) *
      law p k v * p z := by
  exact (matched_pick q p A hp hS (Fin.snoc (α := fun _ => D) v z)).trans
    (by rw [law_join,mul_comm (_ * _),mul_assoc])

theorem adaptive_sample (q : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (S : (Fin m → D) → Fin k ↪o Fin m) (u : Fin k → D)
    (H : (Fin m → D) → Prop) [DecidablePred H] :
    (∑ w : Fin m → D, if H w ∧ w ∘ S w = u then law q m w else 0) ≤
      m.choose k * law q k u := by
  let b (w : Fin m → D) := univ.image (S w)
  let B : Finset (Finset (Fin m)) := univ.powersetCard k
  have hb (w : Fin m → D) : b w ∈ B := mem_powersetCard.mpr
    ⟨subset_univ _,by rw [show b w = _ from rfl,card_image_of_injective _ (S w).injective,
      card_univ,Fintype.card_fin]⟩
  let f (w : Fin m → D) := if H w ∧ w ∘ S w = u then law q m w else 0
  change ∑ w, f w ≤ _
  rw [← sum_fiberwise_of_maps_to (fun w _ => hb w) f]
  have ht : B.card = m.choose k := by simp [B]
  rw [← ht,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun c hc => ?_
  have he := (mem_powersetCard.mp hc).2
  let e : Fin k ↪ Fin m := (c.orderEmbOfFin he).toEmbedding
  rw [← product_sample q hs e u]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun w => b w = c) univ)
    (fun w _ _ => by split; exact law_nonneg q _ hq _; exact le_rfl))
  refine sum_le_sum fun w hw => ?_
  have h : ∀ i, S w i ∈ c := fun i => (mem_filter.mp hw).2 ▸
    (show S w i ∈ b w from mem_image_of_mem _ (mem_univ i))
  have h' : ⇑(S w) = e := orderEmbOfFin_unique he h (S w).strictMono
  unfold f
  rw [h']
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact (h₂ h₁.2).elim
  · exact law_nonneg q _ hq _
  · exact le_rfl

theorem pick_bound (q : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (A : Set D) (S : (Fin m → D) → Fin (k+1) ↪o Fin m)
    (v : Fin k → D) (z : D) :
    PickMass q A S v z ≤ m.choose (k+1) * (law q k v * q z) := by
  rw [← law_join]
  exact adaptive_sample q hq hs S _ (MainWord A k)

end CentralTargetRates
