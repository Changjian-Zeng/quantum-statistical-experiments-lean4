import CtMartRoute
import CtMartRare

namespace CentralTargetRates
open Finset QuantumCommon
open scoped Classical

scoped notation "Picked" => (fun {T D : Type} [Fintype D] [DecidableEq D] {m k : ℕ}
    (q : T → D → ℝ) (A : T → Set D) (S : T → (Fin m → D) → Fin (k+1) ↪o Fin m)
    (r : T → T → ℝ) (i t : T) (v : Fin k → D) (z : D) =>
  r i t * PickMass (q i) (A t) (S t) v z)

variable {T D : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] {m k : ℕ}
local notation "W" => Fin k → D
local notation "Rows" => T → W → ℝ

theorem correct_picks (q p : T → D → ℝ) (A : T → Set D)
    (S : T → (Fin m → D) → Fin (k+1) ↪o Fin m) (hS : ∀ t, IsPick (A t) (S t))
    (r : T → T → ℝ) (hr : ∀ i t, 0 ≤ r i t)
    (hA : ∀ i t, r i t ≠ 0 → A t ⊆ A i)
    (hq : ∀ i x, 0 ≤ q i x) (hs : ∀ i, ∑ x, q i x = 1)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (hcond : ∀ i x, (if x ∈ A i then q i x else 0) =
      p i x * ∑ a, (if a ∈ A i then q i a else 0))
    (hle : ∀ i x, x ∈ A i → q i x ≤ p i x)
    {e η : ℝ} (herr : ∀ i, ∑ t ∈ univ.erase i, r i t ≤ e)
    (he : 2 * ((k:ℝ)+1) * (e * m.choose (k+1)) ≤ 1/4)
    (hη : 0 ≤ η) (hc : 8 * η ≤ 1/((k:ℝ)+1))
    (hd : ∀ i, 1 - η ≤ r i i * (∑ w : Fin m → D,
      if MainWord (A i) k w then law (q i) m w else 0) ∧ r i i ≤ 1)
    (Q R : Rows) (hQ : ∀ i u, Q i u = R i u +
      ∑ t, SlotMass (Picked q A S r i t) (fun v => FlatSlot v) u)
    (hR : ∀ i u, 0 ≤ R i u ∧ R i u ≤ (η-e*m.choose (k+1)) * law (p i) k u)
    (hmass : ∀ i, ∑ u, Q i u = 1) :
    ∃ P : T → W → (Unit ⊕ Fin k) → ℝ,
      (∀ t v a, 0 ≤ P t v a) ∧ (∀ t v, ∑ a, P t v a = 1) ∧
      (∀ t v a, |P t v a - 1/((k:ℝ)+1)| ≤ 8*η) ∧
      ∀ i u, R i u + ∑ t, SlotMass (Picked q A S r i t) (P t) u = law (p i) k u := by
  let M := Picked q A S r
  let d (i : T) := r i i * (∑ w : Fin m → D,
    if MainWord (A i) k w then law (q i) m w else 0)
  have hM (i t : T) (v : W) (z : D) : 0 ≤ M i t v z := by
    refine mul_nonneg (hr _ _) (sum_nonneg fun w _ => ?_)
    split; exact law_nonneg _ _ (hq i) _; exact le_rfl
  have hD (i : T) (v : W) (z : D) : M i i v z = d i * law (p i) k v * p i z := by
    change r i i * PickMass (q i) (A i) (S i) v z = _
    rw [pick_density _ _ _ (hcond i) (hS i)]
    unfold d
    ring
  have hd' (i : T) : 1-η ≤ d i ∧ d i ≤ 1 := by
    refine ⟨(hd i).1,le_trans (mul_le_of_le_one_right (hr i i) ?_) (hd i).2⟩
    refine le_trans ?_ (law_sum (q i) m (hs i)).le
    refine sum_le_sum fun w _ => ?_
    split; exact le_rfl; exact law_nonneg _ _ (hq i) _
  have hd0 (i : T) : 1/2 ≤ d i := by
    have hh : 1/((k:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    linarith only [hc,hh,(hd' i).1]
  have hroute := other_route M p hp r (B := (m.choose (k+1) : ℝ)) (by positivity) herr
    (fun i t _ => scaled_route (q i) (p i) (hq i) (hs i) (hp i) (hS t) (hr i t)
      (fun h x hx => hle i x (hA i t h hx)))
  exact correct_word_mass M p d hM hp ht hd0 hD he hroute Q R hη hc
    (baseline_bound M p hM hp ht d hD hd' hroute Q R hR hQ) hmass hQ

end CentralTargetRates
