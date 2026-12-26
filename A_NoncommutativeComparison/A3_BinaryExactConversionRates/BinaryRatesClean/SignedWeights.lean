import SignedTensor

noncomputable section
namespace RayForms
open Real
set_option maxHeartbeats 850000

variable {J : Type} [Fintype J] {a b : J → ℝ} {d : ℝ}

def signedSum (a b : J → ℝ) (d : ℝ) := ∑ i, b i ^ (1-d⁻¹) * a i ^ d⁻¹

def signedWeight (a b : J → ℝ) (d : ℝ) (i : J) :=
  (a i / b i) ^ d⁻¹ / signedSum a b d

theorem signed_sum_pos [Nonempty J] (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (d : ℝ) :
    0 < signedSum a b d :=
  Finset.sum_pos (fun i _ => mul_pos (rpow_pos_of_pos (hb i) _) (rpow_pos_of_pos (ha i) _))
    Finset.univ_nonempty

theorem signed_weights [Nonempty J] (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hd : 0 < d) :
    (∀ i, 0 < signedWeight a b d i) ∧
    (∑ i, signedWeight a b d i * b i) = 1 ∧
    (∑ i, signedWeight a b d i ^ (1-d) * a i) = signedSum a b d ^ d := by
  have p := signed_sum_pos ha hb d
  have pos (i : J) := div_pos (ha i) (hb i)
  have t (i : J) : 0 < signedWeight a b d i := div_pos (rpow_pos_of_pos (pos i) _) p
  have norm : (∑ i, signedWeight a b d i * b i) = 1 := by
    calc
      _ = (∑ i, b i ^ (1-d⁻¹) * a i ^ d⁻¹) / signedSum a b d := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [signedWeight,div_mul_eq_mul_div,div_rpow (ha i).le (hb i).le,
          rpow_sub (hb i),rpow_one,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]
      _ = 1 := div_self p.ne'
  refine ⟨t,norm,?_⟩
  have power (i : J) : signedWeight a b d i ^ d = (a i / b i) / signedSum a b d ^ d := by
    rw [signedWeight,div_rpow (rpow_pos_of_pos (pos i) _).le p.le,← rpow_mul (pos i).le,
      inv_mul_cancel₀ hd.ne',rpow_one]
  calc
    _ = ∑ i, signedWeight a b d i * b i * signedSum a b d ^ d := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rpow_sub (t i),rpow_one,power]
      have ap := ha i
      have bp := hb i
      have xp := rpow_pos_of_pos p d
      field_simp
    _ = _ := by rw [← Finset.sum_mul,norm,one_mul]

end RayForms
#print axioms RayForms.signedSum
#print axioms RayForms.signedWeight
#print axioms RayForms.signed_sum_pos
#print axioms RayForms.signed_weights