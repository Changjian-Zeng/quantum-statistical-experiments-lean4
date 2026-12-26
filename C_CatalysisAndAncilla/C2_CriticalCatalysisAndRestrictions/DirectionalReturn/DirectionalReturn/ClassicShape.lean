import SpectralReturn

noncomputable section
namespace DirectionalReturn.Classic
open Matrix ZeroInterDuality

variable {I J : Type} {a b h t : ℕ}

def Shape (A : Matrix I I ℂ) : Prop :=
  (∀ x y, x ≠ y → A x y = 0) ∧ ∀ x, A x x ≠ 0

theorem Shape.reindex {A : Matrix I I ℂ} (ha : Shape A) (e : J ≃ I) :
    Shape (A.submatrix e e) :=
  ⟨fun x y h => ha.1 (e x) (e y) (e.injective.ne h), fun x => ha.2 (e x)⟩

theorem Shape.tensor {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
    (ha : Shape A) (hb : Shape B) : Shape (matTensor A B) := by
  constructor
  · intro x y h
    rw [matTensor_apply]
    by_cases l : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have r : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 :=
        fun e => h (finProdFinEquiv.symm.injective (Prod.ext l e))
      rw [hb.1 _ _ r, mul_zero]
    rw [ha.1 _ _ l, zero_mul]
  exact fun x => mul_ne_zero (ha.2 _) (hb.2 _)

theorem Shape.power {A : Matrix (Fin a) (Fin a) ℂ} (ha : Shape A) (n : ℕ) :
    Shape (matTensorPow A n) := by
  induction n with
  | zero =>
    rw [matTensorPow]
    exact ⟨fun _ _ h => Matrix.one_apply_ne h, fun x => by simp⟩
  | succ n ih =>
    rw [matTensorPow]
    exact ih.tensor ha

theorem Shape.sum {D : Fin t → ℕ} {M : ∀ j, Matrix (Fin (D j)) (Fin (D j)) ℂ}
    (hm : ∀ j, Shape (M j)) : Shape (directSumMat D M) := by
  constructor
  · intro x y ne
    rw [directSumMat, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hab : a = b
    · subst b
      by_cases eq : (finSigmaEquiv D).symm x = ⟨j,a⟩
      · have hy : (finSigmaEquiv D).symm y ≠ ⟨j,a⟩ :=
          fun f => ne ((finSigmaEquiv D).symm.injective (eq.trans f.symm))
        simp [blockIso, hy]
      simp [blockIso, eq]
    rw [(hm j).1 _ _ hab, mul_zero, zero_mul]
  intro x
  obtain ⟨⟨j,u⟩,rfl⟩ := (finSigmaEquiv D).surjective x
  rw [directSumMat, Matrix.sum_apply, Finset.sum_eq_single j]
  · simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply,
      Equiv.symm_apply_apply, Sigma.mk.injEq, heq_eq_eq, true_and]
    simpa using (hm j).2 u
  · intro k _ hk
    simp [Matrix.mul_apply, blockIso, Ne.symm hk]
  · simp

theorem catalyst {X : Experiment h a} {Y : Experiment h b}
    (hx : ∀ i, Shape (X i)) (hy : ∀ i, Shape (Y i)) (ht : 0 < t) (i : Fin h) :
    Shape (cyclicShiftCatalyst X Y t i) := by
  have s : Shape (directSumMat (cyclicBlockDim a b t) (cyclicSlotState X Y t i)) :=
    Shape.sum fun j => ((hx i).power _).tensor ((hy i).power _)
  constructor
  · intro x y ne
    rw [cyclicShiftCatalyst, Matrix.smul_apply, s.1 x y ne, smul_zero]
  intro x
  rw [cyclicShiftCatalyst, Matrix.smul_apply, smul_eq_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (s.2 x)

end DirectionalReturn.Classic
