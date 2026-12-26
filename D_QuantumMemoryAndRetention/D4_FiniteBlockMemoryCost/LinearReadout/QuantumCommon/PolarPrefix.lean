import QuantumCommon.PairedBranch

namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {d : ℕ} {σ : Type} {X : σ → Matrix (Fin d) (Fin d) ℂ}
    {K : Matrix (Fin d) (Fin d) ℂ}

private theorem polar_square {A : Matrix (Fin d) (Fin d) ℂ}
    (ha : A.PosDef) (h : K * (A * A) = (A * A) * K) :
    K * A = A * K := by
  have hp : (A * A).PosSemidef := by
    simpa only [ha.isHermitian.eq] using posSemidef_conjTranspose_mul_self A
  have hc : Commute (A * A) K := h.symm
  have ht : Commute (CFC.sqrt (A * A)) K := by
    rw [CFC.sqrt_eq_real_sqrt _ hp.nonneg]
    exact hc.cfcₙ (by rwa [Matrix.star_eq_conjTranspose, hp.isHermitian.eq]) Real.sqrt
  rw [(CFC.sqrt_eq_iff _ _ hp.nonneg ha.posSemidef.nonneg).mpr rfl] at ht
  exact ht.symm

private theorem polar_tail (hx : ∀ i, (X i).PosDef) (t : List σ)
    (h : ∀ i ∈ t, K * X i = X i * K) :
    IsUnit (t.map X).prod ∧ Commute K (t.map X).prod ∧ Commute K (t.map X).prodᴴ := by
  induction t with
  | nil => simp
  | cons i t ih =>
    obtain ⟨hu, hc, hc'⟩ := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    have hi : Commute K (X i) := h i (by simp)
    simp only [List.map_cons, List.prod_cons, conjTranspose_mul, (hx i).isHermitian.eq]
    exact ⟨(hx i).isUnit.mul hu, hi.mul_right hc, hc'.mul_right hi⟩

/-- The Gram matrices of all suffix products determine commutation with every
label in the list. No adjoint condition on the commuting matrix is required. -/
theorem polar_suffix (hx : ∀ i, (X i).PosDef) (w : List σ)
    (h : ∀ s : {t : List σ // t <:+ w},
      K * ((s.val.map X).prodᴴ * (s.val.map X).prod) =
        ((s.val.map X).prodᴴ * (s.val.map X).prod) * K) :
    ∀ i ∈ w, K * X i = X i * K := by
  induction w with
  | nil => simp
  | cons j t ih =>
    have ht : ∀ i ∈ t, K * X i = X i * K := by
      apply ih
      intro s
      refine h ⟨s.val, ?_⟩
      obtain ⟨u, hu⟩ := s.property
      exact ⟨j :: u, by simp only [List.cons_append, hu]⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨hu, hc, hc'⟩ := polar_tail hx t ht
      have he := h ⟨i :: t, ⟨[], rfl⟩⟩
      simp only [List.map_cons, List.prod_cons, conjTranspose_mul,
        (hx i).isHermitian.eq, Matrix.mul_assoc] at he
      apply polar_square (hx i)
      apply hu.mul_right_cancel
      apply ((Matrix.isUnit_conjTranspose _).mpr hu).mul_left_cancel
      simpa only [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc K (t.map X).prodᴴ,
        hc'.eq] using he
    · exact ht i hi

/-- With all labels visited, each row commutes with the same matrix. -/
theorem polar_prefix (hx : ∀ i, (X i).PosDef) (w : List σ) (hw : ∀ i, i ∈ w)
    (h : ∀ s : {t : List σ // t <:+ w},
      K * ((s.val.map X).prodᴴ * (s.val.map X).prod) =
        ((s.val.map X).prodᴴ * (s.val.map X).prod) * K) :
    ∀ i, K * X i = X i * K :=
  fun i => polar_suffix hx w h i (hw i)

end QuantumCommon
