import CtMartPrep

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

scoped notation "ReportBound" => (fun (m k : ℕ) (p e ξ : ℝ) =>
  4 * (1 + (Nat.choose m k : ℝ) + Nat.choose m (k+1)) * e + 32 * ξ / p^k)

theorem report_average (w f : T → ℝ) (i : T) {e b c : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hs : ∑ t, w t = 1) (he : 1-e ≤ w i)
    (hc : 0 ≤ c) (hf : f i ≤ b) (hg : ∀ t, f t ≤ c+b) :
    ∑ t, w t * f t ≤ b + e*c := by
  have hu : w i + ∑ t ∈ univ.erase i, w t = 1 := (add_sum_erase _ _ (mem_univ i)).trans hs
  have hv : ∑ t ∈ univ.erase i, w t ≤ e := by linarith only [he,hu]
  rw [← add_sum_erase _ _ (mem_univ i)]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hf (hw _))
    (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hg t) (hw t)))) ?_
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hv hc,congrArg (· * b) hu]

theorem report_floor (m k : ℕ) {p ξ e x : ℝ} (hp : 0 < p) (hx : 0 ≤ ξ)
    (he : 0 ≤ e) (hf : p^k ≤ x) :
    9*ξ + e * (Nat.choose m k * x) ≤
      (ReportBound m k p e ξ - e*Nat.choose m (k+1)) * x := by
  have hq : 32*ξ ≤ 32*ξ/p^k * x := by
    have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 32*ξ/p^k by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  have ht : e*(Nat.choose m k:ℝ) + 32*ξ/p^k ≤ ReportBound m k p e ξ - e*Nat.choose m (k+1) := by
    linarith only [he,mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Nat.choose m k)),
      mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Nat.choose m (k+1)))]
  linarith only [hx,hq,mul_le_mul_of_nonneg_right ht ((pow_nonneg hp.le k).trans hf)]

theorem report_tail_bound (h : SlotPrep Y B σ γ ε p z π ρ V) (hp : 0 < p)
    (A : Tag → Set D) (ha : ∀ i a, a ∈ A (.inr i) ↔ B a * Y i ≠ 0)
    (R : W → Fin k ↪o Fin m)
    (w : T → Tag → ℝ) (hw : ∀ i t, 0 ≤ w i t) (hw' : ∀ i, ∑ t, w i t = 1)
    {e ξ : ℝ} (he : 0 ≤ e) (he' : ∀ i, 1-e ≤ w i (.inr i)) (hx : 0 ≤ ξ)
    (hf : 2^m * ε^(m-k) ≤ ξ) (r : Tag → T → U → ℝ)
    (hr : ∀ t i u, 0 ≤ r t i u) (ho : ∀ t i u, (∃ j, B (u j) * Y i = 0) → r t i u = 0)
    (ht : ∀ t i u, |r t i u - TailMass (z i) (A t) R u| ≤ 8*ξ)
    (i : T) (u : U) :
    0 ≤ ∑ t, w i t * r t i u ∧
    ∑ t, w i t * r t i u ≤
      (ReportBound m k p e ξ-e*Nat.choose m (k+1)) * law (π i) k u := by
  refine ⟨sum_nonneg (fun t _ => mul_nonneg (hw i t) (hr t i u)),?_⟩
  by_cases hbad : ∃ j, B (u j) * Y i = 0
  · simp only [fun t => ho t i u hbad,mul_zero,sum_const_zero]
    obtain ⟨j,hj⟩ := hbad
    unfold law
    rw [prod_eq_zero (mem_univ j) (h.off i _ hj),mul_zero]
  push Not at hbad
  have hu (j : Fin k) := (ha i (u j)).mpr (hbad j)
  have hm (a : D) := (h.mass i a).le
  have hy : p^k ≤ law (π i) k u := by
    simpa only [prod_const,card_univ,Fintype.card_fin,law] using
      (prod_le_prod₀ (s := univ) (f := fun _ : Fin k => p) (fun _ _ => hp.le)
        (fun j _ => h.lower i _ (hbad j)))
  refine le_trans ?_ (report_floor m k hp hx he hy)
  refine report_average (w i) (fun t => r t i u) (.inr i) (hw i) (hw' i) (he' i)
    (mul_nonneg (by positivity) (law_nonneg _ _ (h.nonneg i) u)) ?_ ?_
  · have ha' := (tail_main_bound (z i) hm (h.total i) (A (.inr i)) R u).trans
      ((prep_failure h i _ (ha i)).trans hf)
    linarith only [ha',(abs_le.mp (ht (.inr i) i u)).2]
  · intro t
    have hc : TailMass (z i) (A t) R u ≤ Nat.choose m k * law (π i) k u :=
      frequent_mass (z i) (π i) hm (h.total i) (A (.inr i)) (prep_condition h i _ (ha i)).2.1
        R (fun w => ¬MainWord (A t) k w) u hu
    linarith only [hc,hx,(abs_le.mp (ht t i u)).2]

end CentralTargetRates
