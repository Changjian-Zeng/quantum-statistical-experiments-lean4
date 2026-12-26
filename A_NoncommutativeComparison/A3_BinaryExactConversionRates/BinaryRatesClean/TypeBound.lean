import GrowthSum
import StackOrder
import TypeWeight
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 550000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J] {s : J → L → ℝ} {r : J → ℝ} {A : ℝ}

theorem type_bound (h : Ordinary c g) (hs : ∀ j i, 0 < s j i) (hr : ∀ j, 0 ≤ r j)
    {n : ℕ} {t : J → ℕ} (ht : t ∈ typeSet J n) (P : Packet L)
    (up : g P ≤ ((n:ℝ)+1)^A * (∏ j, r j ^ t j)^(∑ i, c i)) :
    weightFactor c (typeScale s n t) ^ (∑ i, c i) * g P ≤
      ((n:ℝ)+1)^A * ((∑ j, weightFactor c (s j) * r j)^n)^(∑ i, c i) := by
  have w := (weight_pos c (type_scale_pos hs ht)).le
  have p : 0 ≤ ∏ j, r j ^ t j := Finset.prod_nonneg fun j _ => pow_nonneg (hr j) _
  refine (mul_le_mul_of_nonneg_left up (rpow_nonneg w _)).trans ?_
  rw [mul_left_comm,← Real.mul_rpow w p]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg w p)
    (type_weight h.degree hs hr ht) h.degree.le) (by positivity)

theorem type_order [Nonempty J] (h : Ordinary c g) (hs : ∀ j i, 0 < s j i)
    (hr : ∀ j, 0 ≤ r j) (n : ℕ) (X : Packet L) (Y : ↥(typeSet J n) → Packet L)
    (U : ∀ t, Matrix (Y t).D X.D ℂ)
    (hv : Covers g (∑ t, (U t)ᴴ*U t))
    (le : ∀ t i, U t * X.val i * (U t)ᴴ ≤ typeScale s n t.val i • (Y t).val i)
    (up : ∀ t, g (Y t) ≤ ((n:ℝ)+1)^A * (∏ j, r j ^ t.val j)^(∑ i, c i)) :
    g X ≤ ((n:ℝ)+1)^((Fintype.card J:ℝ)*((∑ i, c i)+1)+A) *
      ((∑ j, weightFactor c (s j) * r j)^(∑ i, c i))^n := by
  let _ : Nonempty ↥(typeSet J n) := (type_nonempty J n).to_subtype
  have e := stack_order h X Y U (fun t => typeScale s n t.val)
    (fun t => type_scale_pos hs t.property) hv le
  have card : (Fintype.card ↥(typeSet J n):ℝ) ≤ ((n:ℝ)+1)^Fintype.card J := by
    rw [Fintype.card_coe]
    exact_mod_cast type_card J n
  have hy : 0 ≤ ∑ j, weightFactor c (s j) * r j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos c (hs j)).le (hr j)
  rw [← growth_combine hy]
  exact growth_sum h.degree (by positivity) (by positivity) card e
    (fun t => type_bound h hs hr t.property (Y t) (up t))

end CongruentForms
#print axioms CongruentForms.type_bound
#print axioms CongruentForms.type_order
