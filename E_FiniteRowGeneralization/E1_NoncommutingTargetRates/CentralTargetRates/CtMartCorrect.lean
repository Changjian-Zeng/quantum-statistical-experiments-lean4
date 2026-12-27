import CtMartSolve

namespace CentralTargetRates
open Finset QuantumCommon

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] {k : ℕ}
local notation "W" => Fin k → D
local notation "A" => Unit ⊕ Fin k
local notation "Rows" => T → W → ℝ

theorem slot_probability (p : D → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (g : W → ℝ) {B : ℝ} (hg : ∀ v, |g v| ≤ B) (hb : 2*B ≤ 1/((k:ℝ)+1))
    (v : W) :
    (∀ a, 0 ≤ (FlatSlot v + Offset p g v) a) ∧
    ∑ a, (FlatSlot v + Offset p g v) a = 1 := by
  constructor
  · intro a
    have h := (offset_bound p g v hp hs hg a).trans hb
    rw [Pi.add_apply,add_comm]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp h).1
  · simp only [Pi.add_apply]
    rw [sum_add_distrib]
    exact (congrArg₂ (· + ·) (flat_total v) (offset_total p g v hs)).trans (add_zero _)

theorem slot_exact (p : D → ℝ) (hs : ∑ a, p a = 1) (g : W → ℝ)
    (hz : ∑ v, law p k v * g v = 0) (d : ℝ) (u : W) :
    SlotMass (fun v z => d * law p k v * p z)
      ((fun v : W => FlatSlot v) + Offset p g) u = d * law p k u * (1 + g u) := by
  rw [slot_mass_add,slot_baseline p hs,slot_diagonal p hs,hz,sub_zero,mul_add,mul_one]

variable (M : T → T → (Fin k → D) → D → ℝ) (p : T → D → ℝ) (d : T → ℝ)

theorem other_equation (hM : ∀ i t v z, 0 ≤ M i t v z)
    (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1) (hd : ∀ i, 1/2 ≤ d i)
    {ε η : ℝ} (he : 2 * ((k:ℝ)+1) * ε ≤ 1/4)
    (hR : ∀ i u a, (∑ t ∈ univ.erase i, ∑ v, ∑ z, Route (M i t) u a v z) ≤
      ε * law (p i) k u) (q : Rows) (hη : 0 ≤ η)
    (hq : ∀ i u, |law (p i) k u - q i u| ≤ η * law (p i) k u)
    (ht : ∀ i, ∑ u, q i u = 1) :
    ∃ g : Rows, ‖g‖ ≤ 4 * η ∧
      (∀ i, ∑ u, law (p i) k u * g i u = 0) ∧
      ∀ i u, d i * law (p i) k u * g i u + OtherMass M (Gain p g) i u =
        law (p i) k u - q i u := by
  obtain ⟨E,hE⟩ := other_linear M p
  have hh (g : Rows) (i : T) (u : W) : |E g i u| ≤ 1/4 * ‖g‖ * law (p i) k u := by
    rw [hE]
    exact (other_bound M hM p hp hs hR g i u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _))
        (law_nonneg _ _ (hp i) u))
  have hz (g : Rows) (i : T) : ∑ u, E g i u = 0 := by
    rw [hE]
    exact other_total M p hs g i
  obtain ⟨g,hg,hg',heq⟩ := solve_centered (fun i => law (p i) k)
    (fun i => law_nonneg _ _ (hp i)) d hd E hh hz (fun i u => law (p i) k u - q i u)
    hη hq (fun i => by rw [sum_sub_distrib,law_sum _ _ (hs i),ht,sub_self])
  rw [hE] at heq
  exact ⟨g,hg,hg',heq⟩

theorem offset_effect (hs : ∀ i, ∑ a, p i a = 1)
    (hD : ∀ i v z, M i i v z = d i * law (p i) k v * p i z)
    (g : Rows) (hz : ∀ i, ∑ u, law (p i) k u * g i u = 0) (i : T) (u : W) :
    (∑ t, SlotMass (M i t) (Gain p g t) u) =
      d i * law (p i) k u * g i u + OtherMass M (Gain p g) i u := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h : M i i = fun v z => d i * law (p i) k v * p i z :=
    funext (fun v => funext (hD i v))
  congr 1
  rw [h,slot_diagonal (p i) (hs i),hz,sub_zero]

theorem correct_word_mass (hM : ∀ i t v z, 0 ≤ M i t v z)
    (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1) (hd : ∀ i, 1/2 ≤ d i)
    (hD : ∀ i v z, M i i v z = d i * law (p i) k v * p i z)
    {ε η : ℝ} (he : 2 * ((k:ℝ)+1) * ε ≤ 1/4)
    (hR : ∀ i u a, (∑ t ∈ univ.erase i, ∑ v, ∑ z, Route (M i t) u a v z) ≤
      ε * law (p i) k u)
    (q R : Rows) (hη : 0 ≤ η) (hc : 8 * η ≤ 1/((k:ℝ)+1))
    (hq : ∀ i u, |law (p i) k u - q i u| ≤ η * law (p i) k u)
    (ht : ∀ i, ∑ u, q i u = 1)
    (hQ : ∀ i u, q i u = R i u + ∑ t, SlotMass (M i t) (fun v => FlatSlot v) u) :
    ∃ P : T → W → A → ℝ,
      (∀ t v a, 0 ≤ P t v a) ∧ (∀ t v, ∑ a, P t v a = 1) ∧
      (∀ t v a, |P t v a - 1/((k:ℝ)+1)| ≤ 8*η) ∧
      ∀ i u, R i u + ∑ t, SlotMass (M i t) (P t) u = law (p i) k u := by
  obtain ⟨g,hg,hz,heq⟩ := other_equation M p d hM hp hs hd he hR q hη hq ht
  have hgb (i : T) (v : W) : |g i v| ≤ 4*η :=
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm _ v).trans ((norm_le_pi_norm g i).trans hg))
  have hP (i : T) := slot_probability (p i) (hp i) (hs i) (g i) (hgb i) (by linarith only [hc])
  refine ⟨fun i => (fun v : W => FlatSlot v) + Gain p g i,
    fun i v => (hP i v).1,fun i v => (hP i v).2,?_,?_⟩
  · intro i v a
    change |1/((k:ℝ)+1) + Offset (p i) (g i) v a - _| ≤ _
    rw [add_sub_cancel_left]
    exact (offset_bound _ _ _ (hp i) (hs i) (hgb i) _).trans (by linarith only)
  · intro i u
    have h (t : T) := slot_mass_add (M i t) (fun v => FlatSlot v) (Gain p g t) u
    rw [sum_congr rfl (fun t _ => h t),sum_add_distrib,← add_assoc,← hQ,
      offset_effect M p d hs hD g hz,heq,add_sub_cancel]

end CentralTargetRates
