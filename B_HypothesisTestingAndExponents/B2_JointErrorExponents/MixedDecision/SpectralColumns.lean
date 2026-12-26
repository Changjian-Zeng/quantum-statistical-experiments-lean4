import GramTruncation

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]


abbrev Above (s : I → H → ℝ) (t : ℝ) := {p : I × H // t ≤ s p.1 p.2}

def sourceGroup (s : I → H → ℝ) (t : ℝ) (a : Above s t) := a.val.1

def sourceMass (s : I → H → ℝ) (t : ℝ) (a : Above s t) := s a.val.1 a.val.2

def sourceColumns (U : I → Mat H) (s : I → H → ℝ) (t : ℝ) : Matrix H (Above s t) ℂ :=
  Matrix.of fun j a => U a.val.1 j a.val.2

def removed (U : I → Mat H) (s : I → H → ℝ) (t : ℝ) (i : I) :=
  U i * diagonal (fun a => if t ≤ s i a then 0 else (s i a : ℂ)) * (U i)ᴴ

def keptLevel (s : I → H → ℝ) (t : ℝ) (i : I) (a : H) :=
  if t ≤ s i a then (s i a : ℂ) else 0

omit [Fintype I] in
theorem source_grouped {U : I → Mat H} (hu : ∀ i, (U i)ᴴ * U i = 1)
    (s : I → H → ℝ) (t : ℝ) :
    grouped ((sourceColumns U s t)ᴴ * sourceColumns U s t) (sourceGroup s t) := by
  rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ he
  change i = j at he
  subst j
  have eq := congrArg (fun X : Mat H => X a b) (hu i)
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply] at eq
  simp only [Matrix.mul_apply,conjTranspose_apply,sourceColumns,of_apply,eq,Subtype.mk.injEq,
    Prod.mk.injEq,true_and]

theorem threshold_part (U : I → Mat H) (s : I → H → ℝ) (t : ℝ) (i : I) :
    spectralPart (sourceColumns U s t) (sourceGroup s t) (sourceMass s t) i =
      U i * diagonal (keptLevel s t i) * (U i)ᴴ := by
  ext a b
  rw [spectralPart,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,sourceColumns,sourceGroup,sourceMass,of_apply]
  let f := fun p : I × H =>
    U p.1 a p.2 * (if p.1 = i then (s p.1 p.2 : ℂ) else 0) * star (U p.1 b p.2)
  change (∑ p : Above s t, f p.val) = _
  rw [subset_sum (fun p : I × H => t ≤ s p.1 p.2) f,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : t ≤ s i j <;> simp [f,h,keptLevel]
  · intro j _ hj
    simp [f,hj]
  simp

omit [Fintype I] [LinearOrder I] in
theorem level_split (U : I → Mat H) (s : I → H → ℝ) (t : ℝ) (i : I) :
    U i * diagonal (fun a => (s i a : ℂ)) * (U i)ᴴ =
    U i * diagonal (keptLevel s t i) * (U i)ᴴ + removed U s t i := by
  rw [removed,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
  congr 3
  funext a
  by_cases h : t ≤ s i a <;> simp [keptLevel,h]

omit [Fintype I] [LinearOrder I] in
theorem removed_positive (U : I → Mat H) {s : I → H → ℝ} (hs : ∀ i a, 0 ≤ s i a)
    (t : ℝ) (i : I) : (removed U s t i).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro a
  simp only [Pi.zero_apply]
  split
  · exact le_rfl
  exact Complex.nonneg_iff.mpr ⟨hs i a,rfl⟩

omit [LinearOrder I] in
theorem removed_total {U : I → Mat H} (hu : ∀ i, (U i)ᴴ * U i = 1)
    (s : I → H → ℝ) {t : ℝ} (ht : 0 < t) :
    discarded (removed U s t) ≤ (Fintype.card I : ℝ) * Fintype.card H * t := by
  have h (i : I) : (removed U s t i).trace.re ≤ (Fintype.card H : ℝ) * t := by
    rw [removed,trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    convert Finset.sum_le_sum (s := Finset.univ) (f := fun a =>
      (if t ≤ s i a then (0 : ℂ) else (s i a : ℂ)).re) (g := fun _ => t) ?_ using 1
    · simp
    intro a _
    split
    · exact ht.le
    next he => exact (lt_of_not_ge he).le
  simpa only [discarded,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

end MultipleDecisions
