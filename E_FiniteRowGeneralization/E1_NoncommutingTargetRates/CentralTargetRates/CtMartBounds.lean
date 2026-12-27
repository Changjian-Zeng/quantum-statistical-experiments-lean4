import CtMartCorrect

namespace CentralTargetRates
open Finset QuantumCommon

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] {k : ℕ}
local notation "W" => Fin k → D
local notation "A" => Unit ⊕ Fin k
local notation "Rows" => T → W → ℝ

variable (M : T → T → (Fin k → D) → D → ℝ) (p : T → D → ℝ)

theorem other_route (hp : ∀ i a, 0 ≤ p i a)
    (w : T → T → ℝ) {e B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, ∑ t ∈ univ.erase i, w i t ≤ e)
    (h : ∀ i t, t ≠ i → ∀ u a, (∑ v, ∑ z, Route (M i t) u a v z) ≤
      w i t * B * law (p i) k u) (i : T) (u : W) (a : A) :
    (∑ t ∈ univ.erase i, ∑ v, ∑ z, Route (M i t) u a v z) ≤
      e * B * law (p i) k u := by
  refine (sum_le_sum fun t ht => h i t (mem_erase.mp ht).1 u a).trans ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw i) hB)
    (law_nonneg _ _ (hp i) u)

theorem other_baseline {ε : ℝ}
    (hR : ∀ i u a, (∑ t ∈ univ.erase i, ∑ v, ∑ z, Route (M i t) u a v z) ≤
      ε * law (p i) k u) (i : T) (u : W) :
    OtherMass M (fun _ v => FlatSlot v) i u ≤ ε * law (p i) k u := by
  let f (t : T) (a : A) := ∑ v, ∑ z, Route (M i t) u a v z
  change (∑ t ∈ univ.erase i, ∑ a, ∑ v, ∑ z, Route (M i t) u a v z * FlatSlot u a) ≤ _
  simp only [← sum_mul]
  change (∑ t ∈ univ.erase i, ∑ a, f t a) * (1/((k:ℝ)+1)) ≤ _
  rw [sum_comm]
  calc
    _ ≤ (∑ _ : A, ε * law (p i) k u) * (1/((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => hR i u a) (by positivity)
    _ = _ := by
      rw [sum_mul,← mul_sum]
      exact (congrArg (ε * law (p i) k u * ·) (flat_total u)).trans (mul_one _)

theorem baseline_bound (hM : ∀ i t v z, 0 ≤ M i t v z)
    (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (d : T → ℝ) (hD : ∀ i v z, M i i v z = d i * law (p i) k v * p i z)
    {ε η : ℝ} (hd : ∀ i, 1 - η ≤ d i ∧ d i ≤ 1)
    (hR : ∀ i u a, (∑ t ∈ univ.erase i, ∑ v, ∑ z, Route (M i t) u a v z) ≤
      ε * law (p i) k u)
    (q R : Rows) (hr : ∀ i u, 0 ≤ R i u ∧ R i u ≤ (η-ε) * law (p i) k u)
    (hQ : ∀ i u, q i u = R i u + ∑ t, SlotMass (M i t) (fun v => FlatSlot v) u)
    (i : T) (u : W) : |law (p i) k u - q i u| ≤ η * law (p i) k u := by
  have hh (t : T) : 0 ≤ SlotMass (M i t) (fun v => FlatSlot v) u := by
    refine sum_nonneg fun a _ => sum_nonneg fun v _ => sum_nonneg fun z _ => mul_nonneg ?_ ?_
    · dsimp only; split; exact hM _ _ _ _; exact le_rfl
    · dsimp only; positivity
  have h0 : 0 ≤ OtherMass M (fun _ v => FlatSlot v) i u := sum_nonneg fun t _ => hh t
  have hx := other_baseline M p hR i u
  have h : M i i = fun v z => d i * law (p i) k v * p i z :=
    funext (fun v => funext (hD i v))
  have hq : q i u = R i u + (d i * law (p i) k u +
      OtherMass M (fun _ v => FlatSlot v) i u) := by
    rw [hQ,← add_sum_erase _ _ (mem_univ i),h,slot_baseline _ (hs i)]
  rw [hq]
  have hy := law_nonneg _ k (hp i) u
  rw [abs_le]
  constructor
  · linarith only [hx,(hr i u).2,mul_le_mul_of_nonneg_right (hd i).2 hy]
  · linarith only [h0,(hr i u).1,mul_le_mul_of_nonneg_right (hd i).1 hy]

end CentralTargetRates
