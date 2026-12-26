import WordGram
import TypeFiber

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory ConsumerResolvent
set_option maxHeartbeats 500000

variable {D E F : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {n : ℕ}

def symAct (A : Matrix E D ℂ) (n : ℕ) : Matrix (↥(typeSet E n)) (↥(typeSet D n)) ℂ :=
  (symColumn E n)ᴴ * rect A n * symColumn D n

theorem sym_projection {J : Type} (M : Matrix (Fin n → D) J ℂ)
    (h : ∀ x y, wordType x = wordType y → ∀ j, M x j = M y j) :
    symColumn D n * ((symColumn D n)ᴴ * M) = M := by
  let N : Matrix (↥(typeSet D n)) J ℂ := Matrix.of fun t j =>
    ((Real.sqrt (multiplicity n t.val) : ℝ) : ℂ) * M (reprWord t) j
  have eq : symColumn D n * N = M := by
    ext x j : 1
    let t : ↥(typeSet D n) := ⟨wordType x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    rw [Matrix.mul_apply,Finset.sum_eq_single t]
    · have pos : 0 < (multiplicity n t.val : ℝ) := Nat.cast_pos.mpr (multiplicity_pos t.property)
      have nz : ((Real.sqrt (multiplicity n t.val) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne'
      rw [symColumn,Matrix.of_apply,ite_eq_left (show wordType x = t.val from rfl)]
      change _ * (((Real.sqrt (multiplicity n t.val) : ℝ) : ℂ) * M (reprWord t) j) = _
      rw [inv_mul_cancel_left₀ nz]
      exact h _ _ (repr_type t) j
    · intro u _ ne
      have no : wordType x ≠ u.val := fun e => ne (Subtype.ext e.symm)
      simp [symColumn,no]
    · simp
  rw [← eq,← Matrix.mul_assoc (symColumn D n)ᴴ,sym_iso,Matrix.one_mul]

theorem sym_range (A : Matrix E D ℂ) (n : ℕ) :
    symColumn E n * symAct A n = rect A n * symColumn D n := by
  rw [symAct,Matrix.mul_assoc (symColumn E n)ᴴ]
  apply sym_projection
  intro x y h j
  obtain ⟨σ,rfl⟩ := word_permutation h
  let e := Equiv.arrowCongr σ.symm (Equiv.refl D)
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv e _ _ fun z => ?_
  rw [show e z = z ∘ σ from rfl,sym_perm]
  exact congrArg (· * symColumn D n z j) (Equiv.prod_comp σ (fun i => A (x i) (z i))).symm

theorem symAct_mul (A : Matrix F E ℂ) (B : Matrix E D ℂ) (n : ℕ) :
    symAct A n * symAct B n = symAct (A*B) n := by
  rw [symAct,Matrix.mul_assoc,sym_range,Matrix.mul_assoc,
    ← Matrix.mul_assoc (rect A n),rect_mul,symAct,Matrix.mul_assoc]

theorem symAct_star (A : Matrix E D ℂ) (n : ℕ) : (symAct A n)ᴴ = symAct Aᴴ n := by
  rw [symAct,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    rect_star,symAct,Matrix.mul_assoc]

theorem symAct_tensor (A : Sq D) (n : ℕ) :
    symAct A n = (symColumn D n)ᴴ * tensorPowerMat A n * symColumn D n := rfl

theorem symAct_one (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    symAct (1:Sq D) n = 1 := by
  rw [symAct_tensor,tensorPowerMat_one,Matrix.mul_one,sym_iso]

end CongruentForms
#print axioms CongruentForms.symAct
#print axioms CongruentForms.sym_projection
#print axioms CongruentForms.sym_range
#print axioms CongruentForms.symAct_mul
#print axioms CongruentForms.symAct_star
#print axioms CongruentForms.symAct_tensor
#print axioms CongruentForms.symAct_one
