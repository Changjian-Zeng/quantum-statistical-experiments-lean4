import CtMartTail

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}

def IsFrequent (l : ℕ) (R : (Fin m → D) → Fin k ↪o Fin m) : Prop :=
  ∀ (w : Fin m → D) (j : Fin k), l ≤ (univ.filter fun i => w i = w (R w j)).card

theorem frequent_exists (m k l : ℕ) (h : k + Fintype.card D * l ≤ m) :
    ∃ R : (Fin m → D) → Fin k ↪o Fin m, IsFrequent l R := by
  let V (w : Fin m → D) (x : D) := univ.filter fun i => w i = x
  let B (w : Fin m → D) := univ.filter fun i => l ≤ (V w (w i)).card
  have hB (w : Fin m → D) : k ≤ (B w).card := by
    let E := univ.filter fun a => (V w a).card < l
    let U := univ.filter fun i => ¬ l ≤ (V w (w i)).card
    have he : U ⊆ E.biUnion (V w) := by
      intro j hj
      exact mem_biUnion.mpr ⟨w j, mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hj).2⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hu : U.card ≤ Fintype.card D * l :=
      (card_le_card he).trans ((card_biUnion_le_card_mul E (V w) l
        (fun _ ha => (mem_filter.mp ha).2.le)).trans (Nat.mul_le_mul_right _ (card_le_univ _)))
    have heq : (B w).card + U.card = m := by
      simpa only [card_univ,Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := univ) (fun i => l ≤ (V w (w i)).card))
    omega
  refine ⟨fun w => (Fin.castLEOrderEmb (hB w)).trans ((B w).orderEmbOfFin rfl),?_⟩
  intro w j
  exact (mem_filter.mp (orderEmbOfFin_mem (B w) rfl (Fin.castLEOrderEmb (hB w) j))).2

theorem frequent_illegal (q : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (A : Set D) {ε : ℝ} (he : (∑ x, if x ∉ A then q x else 0) ≤ ε)
    {l : ℕ} {R : (Fin m → D) → Fin k ↪o Fin m} (hR : IsFrequent l R)
    (H : (Fin m → D) → Prop) [DecidablePred H]
    (hbad : ∀ w, H w → ∃ j, w (R w j) ∉ A) :
    (∑ w : Fin m → D, if H w then law q m w else 0) ≤ (2:ℝ)^m * ε^l := by
  apply rare_bound q hq hs A he
  intro w hw
  obtain ⟨j,hj⟩ := hbad w hw
  refine (hR w j).trans (card_le_card ?_)
  simp only [Set.mem_compl_iff]
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; exact hj⟩

theorem frequent_mass (q p : D → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (A : Set D) (ha : ∀ x ∈ A, q x ≤ p x)
    (R : (Fin m → D) → Fin k ↪o Fin m)
    (H : (Fin m → D) → Prop) [DecidablePred H]
    (u : Fin k → D) (hu : ∀ j, u j ∈ A) :
    (∑ w : Fin m → D, if H w ∧ w ∘ R w = u then law q m w else 0) ≤
      m.choose k * law p k u :=
  (adaptive_sample q hq hs R u H).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => hq _) (fun j _ => ha _ (hu j))) (by positivity))

end CentralTargetRates
