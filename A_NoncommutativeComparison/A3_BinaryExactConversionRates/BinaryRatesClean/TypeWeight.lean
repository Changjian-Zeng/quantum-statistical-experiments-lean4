import StackWeight
import TypeCount

noncomputable section
namespace CongruentForms
open Real
set_option maxHeartbeats 1500000

variable {L J : Type} [Fintype J] [DecidableEq J] {s : J → L → ℝ}
    {n : ℕ} {t : J → ℕ} {c : L → ℝ} {r : J → ℝ}

def typeScale (s : J → L → ℝ) (n : ℕ) (t : J → ℕ) (i : L) :=
  (multiplicity n t : ℝ) * ∏ j, s j i ^ t j

theorem type_scale_pos (hs : ∀ j i, 0 < s j i) (ht : t ∈ typeSet J n) (i : L) :
    0 < typeScale s n t i :=
  mul_pos (Nat.cast_pos.mpr (multiplicity_pos ht)) (Finset.prod_pos fun j _ => pow_pos (hs j i) _)

variable [Fintype L]

omit [DecidableEq J] in
theorem weight_product (c : L → ℝ) (hs : ∀ j i, 0 < s j i) :
    weightFactor c (fun i => ∏ j, s j i) = ∏ j, weightFactor c (s j) := by
  rw [weight_exp c (fun i => Finset.prod_pos fun j _ => hs j i)]
  have eq (i : L) : log (∏ j, s j i) = ∑ j, log (s j i) :=
    Real.log_prod (fun j _ => (hs j i).ne')
  simp only [eq,Finset.sum_mul]
  rw [Finset.sum_comm,Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => (weight_exp c (hs j)).symm

theorem type_weight_eq (hd : 0 < ∑ i, c i) (hs : ∀ j i, 0 < s j i)
    (ht : t ∈ typeSet J n) :
    weightFactor c (typeScale s n t) =
      (multiplicity n t : ℝ) * ∏ j, weightFactor c (s j) ^ t j := by
  have hp : 0 < (multiplicity n t : ℝ) := Nat.cast_pos.mpr (multiplicity_pos ht)
  unfold typeScale
  rw [weight_scale hd hp (fun i => Finset.prod_pos fun j _ => pow_pos (hs j i) (t j)),
    weight_product c (s := fun j i => s j i ^ t j) (fun j i => pow_pos (hs j i) _)]
  exact congrArg _ (Finset.prod_congr rfl fun j _ => weight_pow c (hs j) (t j))

theorem type_weight (hd : 0 < ∑ i, c i) (hs : ∀ j i, 0 < s j i)
    (hr : ∀ j, 0 ≤ r j) (ht : t ∈ typeSet J n) :
    weightFactor c (typeScale s n t) * (∏ j, r j ^ t j) ≤
      (∑ j, weightFactor c (s j) * r j)^n := by
  have e := type_term (fun j => weightFactor c (s j) * r j)
    (fun j => mul_nonneg (weight_pos c (hs j)).le (hr j)) ht
  rw [type_weight_eq hd hs ht,mul_assoc]
  simpa only [mul_pow,Finset.prod_mul_distrib] using e

end CongruentForms
#print axioms CongruentForms.typeScale
#print axioms CongruentForms.type_scale_pos
#print axioms CongruentForms.weight_product
#print axioms CongruentForms.type_weight_eq
#print axioms CongruentForms.type_weight