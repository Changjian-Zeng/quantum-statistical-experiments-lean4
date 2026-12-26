import TypeCount

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert
set_option maxHeartbeats 450000

def symColumn (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    Matrix (Fin n → D) (↥(typeSet D n)) ℂ :=
  Matrix.of fun x t =>
    if wordType x = t.val then ((Real.sqrt (multiplicity n t.val) : ℝ) : ℂ)⁻¹ else 0

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

theorem sym_eq {x y : Fin n → D} (h : wordType x = wordType y) (t : ↥(typeSet D n)) :
    symColumn D n x t = symColumn D n y t := by
  simp only [symColumn,Matrix.of_apply,h]

omit [Fintype D] in
theorem wordType_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → D) :
    wordType (x ∘ σ) = wordType x := by
  funext j
  simpa [wordType] using Equiv.sum_comp σ (fun i => if x i = j then (1:ℕ) else 0)

theorem sym_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → D) (t : ↥(typeSet D n)) :
    symColumn D n (x ∘ σ) t = symColumn D n x t := sym_eq (wordType_perm σ x) t

theorem sym_entry (x : Fin n → D) (t : ↥(typeSet D n)) :
    star (symColumn D n x t) * symColumn D n x t =
      if wordType x = t.val then (multiplicity n t.val : ℂ)⁻¹ else 0 := by
  by_cases h : wordType x = t.val
  · have e := congrArg Complex.ofReal (Real.mul_self_sqrt
      (Nat.cast_nonneg (α := ℝ) (multiplicity n t.val)))
    rw [Complex.ofReal_mul,Complex.ofReal_natCast] at e
    simp [symColumn,h,← mul_inv,e]
  · simp [symColumn,h]

theorem sym_iso (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    (symColumn D n)ᴴ * symColumn D n = 1 := by
  ext t u : 1
  rw [Matrix.mul_apply]
  by_cases e : t = u
  · subst u
    simp only [Matrix.one_apply_eq,conjTranspose_apply,sym_entry,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul]
    change (multiplicity n t.val : ℂ) * _ = 1
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (multiplicity_pos t.property).ne')
  · rw [Matrix.one_apply_ne e]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : wordType x = t.val
    · have ne : wordType x ≠ u.val := fun a => e (Subtype.ext (h.symm.trans a))
      simp [symColumn,ne]
    · simp [symColumn,h]

end CongruentForms
#print axioms CongruentForms.symColumn
#print axioms CongruentForms.sym_eq
#print axioms CongruentForms.wordType_perm
#print axioms CongruentForms.sym_perm
#print axioms CongruentForms.sym_entry
#print axioms CongruentForms.sym_iso
