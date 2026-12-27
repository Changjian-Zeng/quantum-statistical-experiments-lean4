import ChKrausMode

namespace ChebyshevSelector
open Matrix Finset BlockDiagMemory
variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {P : Matrix J J ℂ}

scoped notation "OccupQ" =>
  (fun {D J : Type} [Fintype D] [DecidableEq D] [DecidableEq J]
      (P : Matrix J J ℂ) (S : Finset D) =>
    OccupTensor (fun j : D => ite (j ∈ S) ((1 : Matrix J J ℂ) - P) (1 : Matrix J J ℂ)))

scoped notation "OccupCount" =>
  (fun (D : Type) {J : Type} [Fintype D] [DecidableEq D] [DecidableEq J]
      (P : Matrix J J ℂ) => ∑ j : D, OccupQ P (Singleton.singleton j : Finset D))

theorem occup_ext (P : Matrix J J ℂ) {K L : Matrix (D → J) (D → J) ℂ}
    (h : ∀ A : Finset D, K * Occup P A = L * Occup P A) : K = L := by
  have hh := Fintype.sum_congr _ _ h
  rw [← Matrix.mul_sum,← Matrix.mul_sum,occup_total,Matrix.mul_one,Matrix.mul_one] at hh
  exact hh

omit [Fintype J] in
theorem occup_sum_star (hp : Pᴴ = P) (f : Finset D → ℝ) :
    (OccupSum P f)ᴴ = OccupSum P f := by
  dsimp only
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,occup_star hp]

theorem occup_sum_mul (hp : P * P = P) (f : Finset D → ℝ) (A : Finset D) :
    OccupSum P f * Occup P A = (f A:ℂ) • Occup P A := by
  dsimp only
  rw [Matrix.sum_mul,Finset.sum_eq_single A]
  · rw [Matrix.smul_mul,occup_mul hp,ite_eq_left rfl]
  · intro B _ hb
    rw [Matrix.smul_mul,occup_mul hp,ite_eq_right hb,smul_zero]
  · simp

theorem occup_sum_prod (hp : P * P = P) (f g : Finset D → ℝ) :
    OccupSum P f * OccupSum P g = OccupSum P (fun A => f A * g A) := by
  refine occup_ext P fun A => ?_
  rw [Matrix.mul_assoc,occup_sum_mul hp g,Matrix.mul_smul,occup_sum_mul hp f,
    occup_sum_mul hp,smul_smul,mul_comm,Complex.ofReal_mul]

theorem occup_q_mul (hp : P * P = P) (S A : Finset D) :
    OccupQ P S * Occup P A = if S ⊆ A then Occup P A else 0 := by
  dsimp only
  rw [occup_tensor_mul]
  by_cases h : S ⊆ A
  · rw [ite_eq_left h]
    congr 1
    funext j
    by_cases hj : j ∈ S
    · simp [hj,h hj,Matrix.sub_mul,Matrix.mul_sub,hp]
    · simp [hj]
  rw [ite_eq_right h]
  obtain ⟨j,hj,hh⟩ := not_subset.mp h
  ext x y
  rw [Matrix.zero_apply]
  apply Finset.prod_eq_zero (mem_univ j)
  have he : (if j ∈ S then 1 - P else (1 : Matrix J J ℂ)) *
      (if j ∈ A then 1 - P else P) = 0 := by
    simp [hj,hh,Matrix.sub_mul,hp]
  simp only [he,Matrix.zero_apply]

theorem occup_q_span (hp : P * P = P) (S : Finset D) :
    OccupQ P S = OccupSum P (fun A => if S ⊆ A then 1 else 0) := by
  refine occup_ext P fun A => ?_
  rw [occup_q_mul hp,occup_sum_mul hp]
  by_cases h : S ⊆ A <;> simp [h]

theorem occup_q_union (hp : P * P = P) (S T : Finset D) :
    OccupQ P S * OccupQ P T = OccupQ P (S ∪ T) := by
  rw [occup_q_span hp,occup_q_span hp,occup_sum_prod hp,occup_q_span hp]
  congr 1
  ext A
  by_cases hs : S ⊆ A <;> by_cases ht : T ⊆ A <;> simp [union_subset_iff,hs,ht]

theorem occup_count_mul (hp : P * P = P) (A : Finset D) :
    OccupCount D P * Occup P A = (A.card:ℂ) • Occup P A := by
  dsimp only
  rw [Matrix.sum_mul]
  simp only [occup_q_mul hp,singleton_subset_iff,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,Nat.cast_smul_eq_nsmul]

end ChebyshevSelector
