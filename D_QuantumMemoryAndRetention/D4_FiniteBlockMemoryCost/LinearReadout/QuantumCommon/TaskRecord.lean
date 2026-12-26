import QuantumCommon.ManyReadout

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {T J I : Type} {Z : T → Type} [Fintype F] [Fintype J]

def recordLaw (A : J → Matrix (Fin d) F ℂ) (P : Matrix F F ℂ)
    (M : J → I → Matrix (Fin d) (Fin d) ℂ) (i : I) : ℝ :=
  ∑ j, testRow (M j) (A j * P * (A j)ᴴ) i

/-- A finite classical label and a system of dimension at most d.
Each task uses its own outcome set; the encoder is fixed before the task. -/
def taskRecord [DecidableEq F] [∀ t, Fintype (Z t)]
    (P Q : Matrix F F ℂ) (d : ℕ) (X Y : (t : T) → Z t → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → Matrix (Fin d) F ℂ),
    (∑ j, (A j)ᴴ * A j = 1) ∧
    ∀ t, ∃ M : J → Z t → Matrix (Fin d) (Fin d) ℂ,
      (∀ j i, (M j i).PosSemidef) ∧ (∀ j, ∑ i, M j i = 1) ∧
      recordLaw A P M = X t ∧ recordLaw A Q M = Y t

def taskCopies [DecidableEq F] [∀ t, Fintype (Z t)]
    (P Q : Matrix F F ℂ) (d : ℕ) (X Y : (t : T) → Z t → ℝ) (n : ℕ) : Prop :=
  taskRecord (tensorPowerMat P n) (tensorPowerMat Q n) d X Y

theorem private_apply {O : Type} [Fintype O] (k : Fin 2 ⊕ O → ℝ)
    (i : Fin 2) (f : ℝ) (x : O → ℝ) :
    ∑ t, k t * riskPrivate i f x t =
      (1-f)*k (.inl i) + f * ∑ t, k (.inr t)*x t := by
  rw [Fintype.sum_sum_type]
  simp only [riskPrivate,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem success_apply {G O : Type} [Fintype G] [Fintype O]
    [DecidableEq G] {S : Matrix G G ℂ} (hs : IsQuantumState S)
    {E : Fin 3 → Matrix G G ℂ} (he : ∑ i, E i = 1)
    (k : Fin 2 ⊕ O → ℝ) (x : O → ℝ) (i : Fin 2)
    (h : (i = 0 ∧ testRow E S 1 = 0) ∨ (i = 1 ∧ testRow E S 0 = 0)) :
    testRow E S 0*k (.inl 0) + testRow E S 1*k (.inl 1) +
      testRow E S 2 * (∑ t, k (.inr t)*x t) =
      ∑ t, k t * riskPrivate i (testRow E S 2) x t := by
  have ht := risk_test_total S he
  rw [Fin.sum_univ_three, hs.2, Complex.one_re] at ht
  rw [private_apply]
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rw [h,zero_mul,add_zero,show 1 - testRow E S 2 = testRow E S 0 by linarith]
  · rw [h,zero_mul,zero_add,show 1 - testRow E S 2 = testRow E S 1 by linarith]

end QuantumCommon
