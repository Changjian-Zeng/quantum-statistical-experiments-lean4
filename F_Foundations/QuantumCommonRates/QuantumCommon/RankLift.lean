import QuantumCommon.Section

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {α ο : Type} [Fintype α] [DecidableEq α] [Fintype ο] [DecidableEq ο]

omit [DecidableEq ι] [DecidableEq ο] in
private theorem annihilate_ker (A : Matrix ι α ℂ) {r : ℕ} (B : Fin r → Matrix ο α ℂ)
    (hg : ∑ t, (B t)ᴴ * B t = Aᴴ * A) (K : Matrix α ι ℂ) (hk : A * K * A = A) :
    ∀ t, B t * K * A = B t := by
  let J := K * A - 1
  have hj : A * J = 0 := by
    dsimp [J]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hk, sub_self]
  have hs : ∑ t, (B t * J)ᴴ * (B t * J) = 0 := by
    calc
      _ = Jᴴ * (∑ t, (B t)ᴴ * B t) * J := by
        simp only [Matrix.conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
      _ = 0 := by
        rw [hg, Matrix.mul_assoc, Matrix.mul_assoc, hj, Matrix.mul_zero, Matrix.mul_zero]
  intro t
  have hn : ∀ t ∈ Finset.univ, 0 ≤ (B t * J)ᴴ * (B t * J) :=
    fun t _ => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hs t (Finset.mem_univ _))
  dsimp [J] at hz
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at hz
  exact sub_eq_zero.mp hz

omit [Fintype ο] in
private theorem rank_single_one (o : ο) (i : ι) : (single o i (1 : ℂ)).rank ≤ 1 := by
  have h : single o i (1 : ℂ) = single o () (1 : ℂ) * single () i (1 : ℂ) := by
    rw [single_mul_single_same, one_mul]
  rw [h]
  apply (rank_mul_le_left (single o () (1 : ℂ)) (single () i (1 : ℂ))).trans
  simpa using rank_le_card_width (single o () (1 : ℂ))

private theorem residual_kraus (o : ο) (P : Matrix ι ι ℂ) :
    (∑ i : ι, (single o i (1 : ℂ) * P)ᴴ * (single o i (1 : ℂ) * P)) = Pᴴ * P := by
  have aux (i : ι) : (single o i (1 : ℂ) * P)ᴴ * (single o i (1 : ℂ) * P) =
      Pᴴ * single i i (1 : ℂ) * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc Pᴴ, single_mul_single_same, one_mul]
  simp only [aux, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]

/-- Lift an arbitrary factorization of the source Gram matrix to a single
    trace-preserving channel, retaining the Kraus rank bound of each Kraus factor.
    Outside the prepared subspace the extra factors reset the output to o.
    The same channel works for every matrix X, including cross terms. -/
theorem rank_lift [Nonempty ο] (A : Matrix ι α ℂ) (r k : ℕ)
    (B : Fin r → Matrix ο α ℂ) (hk : 1 ≤ k) (hb : ∀ t, (B t).rank ≤ k)
    (hg : ∑ t, (B t)ᴴ * B t = Aᴴ * A) :
    ∃ Φ : CPTPMap ι ο, (∀ t, (Φ.kraus t).rank ≤ k) ∧
      ∀ X : Matrix α α ℂ, Φ.apply (A * X * Aᴴ) = ∑ t, B t * X * (B t)ᴴ := by
  obtain ⟨K, hK, hP⟩ := orthogonalSection A
  have hB := annihilate_ker A B hg K hK
  let P := 1 - A * K
  have hp : P * A = 0 := by
    rw [show P = 1 - A * K from rfl, Matrix.sub_mul, Matrix.one_mul, hK, sub_self]
  have hpp : Pᴴ * P = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, hP, sub_self, sub_zero]
    have hh := congrArg Matrix.conjTranspose hP
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP] at hh
    rw [← hh]
  obtain ⟨o⟩ := ‹Nonempty ο›
  let F : Fin r ⊕ ι → Matrix ο ι ℂ :=
    Sum.elim (fun t => B t * K) (fun i => single o i (1 : ℂ) * P)
  let e := Fintype.equivFin (Fin r ⊕ ι)
  have hf : ∑ j, (F (e.symm j))ᴴ * F (e.symm j) = 1 := by
    have hpart : ∑ t, (B t * K)ᴴ * (B t * K) = A * K := by
      calc
        _ = Kᴴ * (∑ t, (B t)ᴴ * B t) * K := by
          simp only [Matrix.conjTranspose_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
        _ = A * K := by
          rw [hg, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_assoc, hP]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr,
      hpart, residual_kraus, hpp]
    exact add_sub_cancel _ _
  refine ⟨{ krausLen := Fintype.card (Fin r ⊕ ι), kraus := fun j => F (e.symm j),
            trace_preserving := hf }, ?_, ?_⟩
  · intro j
    change (F (e.symm j)).rank ≤ k
    cases e.symm j with
    | inl t => exact (rank_mul_le_left (B t) K).trans (hb t)
    | inr i =>
      exact (rank_mul_le_left (single o i (1 : ℂ)) P).trans ((rank_single_one o i).trans hk)
  · intro X
    change ∑ j, F (e.symm j) * (A * X * Aᴴ) * (F (e.symm j))ᴴ = _
    have hu (T : Matrix ο ι ℂ) :
        T * (A * X * Aᴴ) * Tᴴ = T * A * X * (T * A)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hz (i : ι) : single o i (1 : ℂ) * P * A = 0 := by
      rw [Matrix.mul_assoc, hp, Matrix.mul_zero]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr,
      hu, hB, hz, Matrix.zero_mul, Finset.sum_const_zero, add_zero]

end QuantumCommon
