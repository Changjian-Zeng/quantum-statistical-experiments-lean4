import CtMartAverage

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

theorem report_shrink (w : Tag → ℝ) (hw : ∀ t, 0 ≤ w t) (hw' : ∑ t, w t = 1)
    (i : T) {e ξ : ℝ} (he' : 1-e ≤ w (.inr i)) (hx : 0 ≤ ξ) :
    ∑ t ∈ univ.erase i, w (.inr t) * (1-ξ) ≤ e := by
  have hh := hw (.inl ())
  rw [Fintype.sum_sum_type, Fintype.sum_unique,
    ← add_sum_erase _ _ (mem_univ i)] at hw'
  refine le_trans (sum_le_sum fun t _ => mul_le_of_le_one_right (hw (.inr t)) (by linarith)) ?_
  linarith only [hh,he',hw']

theorem report_margin {p e ξ : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (he : 0 ≤ e)
    (hx : 0 ≤ ξ) (hc : 8 * ReportBound m k p e ξ ≤ 1/((k:ℝ)+1)) :
    e + 2*ξ ≤ ReportBound m k p e ξ ∧
    2 * ((k:ℝ)+1) * (e * m.choose (k+1)) ≤ 1/4 := by
  have hu : 32*ξ ≤ 32*ξ / p^k := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hp')
  have hq : e + 2*ξ + e*m.choose (k+1) ≤ ReportBound m k p e ξ := by
    linarith only [he,hx,hu,mul_nonneg he (Nat.cast_nonneg (α := ℝ) (m.choose k)),
      mul_nonneg he (Nat.cast_nonneg (α := ℝ) (m.choose (k+1)))]
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans hq,?_⟩
  have ht : e*m.choose (k+1) ≤ ReportBound m k p e ξ :=
    (le_add_of_nonneg_left (by positivity)).trans hq
  linarith only [(le_div_iff₀ (by positivity)).mp hc,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem report_diag {w e ξ a η : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (he : 1-e ≤ w)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1) (ha : 1-a ≤ ξ) (hb : e + 2*ξ ≤ η) :
    1 - η ≤ w * (1-ξ) * a ∧ w * (1-ξ) ≤ 1 := by
  have ht : w * (1-ξ) ≤ 1 := (mul_le_of_le_one_right hw (by linarith)).trans hu
  have hr : 1-e-ξ ≤ w * (1-ξ) := by
    linarith only [he,mul_le_mul_of_nonneg_right hu hx]
  have hs := mul_le_mul_of_nonneg_left ha (mul_nonneg hw (sub_nonneg.mpr hx'))
  exact ⟨by linarith only [hr,hs,hb,mul_le_mul_of_nonneg_right ht hx],ht⟩

theorem report_scale (c : ℝ) (M : U → D → ℝ) (P : U → H → ℝ) (u : U) :
    SlotMass (fun v a => c * M v a) P u = c * SlotMass M P u := by
  simp only [mul_sum, mul_ite, mul_zero, ← mul_assoc]

omit [DecidableEq T] in
theorem report_decomp (w r f : Tag → ℝ) (hf : f (.inl ()) = 0) (ξ : ℝ) :
    (∑ t, w t * (r t + (1-ξ)*f t)) =
      (∑ t, w t * r t) + ∑ t : T, w (.inr t) * (1-ξ) * f (.inr t) := by
  simp only [mul_add,sum_add_distrib,← mul_assoc]
  congr 1
  rw [Fintype.sum_sum_type,Fintype.sum_unique,show (default : Unit) = () by rfl,
    hf,mul_zero,zero_add]

omit [DecidableEq T] in
theorem report_any (M : Tag → U → D → ℝ) (hM : ∀ v a, M (.inl ()) v a = 0)
    (w : Tag → ℝ) (r : Tag → ℝ) (ξ : ℝ) (P : Tag → U → H → ℝ) (u : U) :
    (∑ t, w t * (r t + (1-ξ)*SlotMass (M t) (P t) u)) =
      (∑ t, w t * r t) +
      ∑ t : T, SlotMass
        (fun v a => w (.inr t) * (1-ξ) * M (.inr t) v a)
        (P (.inr t)) u := by
  have hz : SlotMass (M (.inl ())) (P (.inl ())) u = 0 := by
    simp only [hM,ite_self,zero_mul,sum_const_zero]
  refine (report_decomp w r
    (fun t => SlotMass (M t) (P t) u) hz ξ).trans ?_
  exact congrArg ((∑ t, w t * r t) + ·) (sum_congr rfl fun t _ =>
    (report_scale (w (.inr t) * (1-ξ)) (M (.inr t)) (P (.inr t)) u).symm)

omit [DecidableEq T] in
theorem report_form (q : D → ℝ) (A : Tag → Set D) (ha : A (.inl ()) = ∅)
    (S : Tag → W → Fin (k+1) ↪o Fin m)
    (w : T → Tag → ℝ) (r : Tag → T → U → ℝ) (ξ : ℝ) (P : Tag → U → H → ℝ)
    (i : T) (u : U) :
    (∑ t, w i t * (r t i u + (1-ξ)*SlotMass (PickMass q (A t) (S t)) (P t) u)) =
      (∑ t, w i t * r t i u) +
      ∑ t : T, SlotMass
        (fun v a => w i (.inr t) * (1-ξ) * PickMass q (A (.inr t)) (S (.inr t)) v a)
        (P (.inr t)) u := by
  let M (t : Tag) : U → D → ℝ := PickMass q (A t) (S t)
  have hz (v : U) (a : D) : M (.inl ()) v a = 0 := by simp [M,ha,MainWord]
  have hh := report_any M hz (w i) (fun t => r t i u) ξ P u
  dsimp only [M] at hh ⊢
  exact hh

end CentralTargetRates
