import CommonReturn.Rates

noncomputable section
namespace CommonReturn
open Real LatticeReturn AuxiliaryRadius QuantumCommon FlagCriteria.Radius Filter Topology
open Matrix BlockDiagMemory SymmetricReturn LatticeReturn.Family
open scoped Kronecker
set_option maxHeartbeats 1200000

theorem preserve_noncommuting {U : Type} [Fintype U]
    {T : Fin 2 → Matrix U U ℂ} (hne : T 0 * T 1 ≠ T 1 * T 0) (C : Step) :
    (C.diagonal 0 ⊗ₖ T 0) * (C.diagonal 1 ⊗ₖ T 1) ≠
      (C.diagonal 1 ⊗ₖ T 1) * (C.diagonal 0 ⊗ₖ T 0) := by
  intro e
  obtain ⟨i,_⟩ := C.zero
  rw [← mul_kronecker_mul,← mul_kronecker_mul] at e
  apply hne
  ext a b
  have g := congrArg (fun M => M (i,a) (i,b)) e
  simp only [kronecker_apply,Step.diagonal,diagLaw,diagonal_mul_diagonal,diagonal_apply_eq] at g
  rw [mul_comm ((C.prob (ReturnGrid.level 1) i : ℝ) : ℂ)
    ((C.prob (ReturnGrid.level 0) i : ℝ) : ℂ)] at g
  exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (C.prob_pos _ i).ne')
    (Complex.ofReal_ne_zero.mpr (C.prob_pos _ i).ne')) g

theorem family (k : ℕ) (hk : 2 ≤ k) :
    ∃ (B : ℕ) (a : ℝ) (hb : 1 < (B:ℝ)) (ha : 0 < a) (ha' : a < 1),
      let C := spread B a hb ha ha'
      Contact C base cost ∧ C.variance 0 = target k ∧
      radiusLimit C.diagonal base.diagonal (k-1) (radius (target k) (1/2) cost) ∧
      (∀ᶠ n : ℕ in atTop,
        (∀ m, plainBlocks C.diagonal base.diagonal n m ↔ m ≤ n-k) ∧
        IsLeast {r : ℕ | ∃ K : Register r, available C.diagonal base.diagonal (k-1) n K} 2) ∧
      (∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ K : Register r, PairwiseAux K →
        information K ≤ M → ∀ m, fixedBlocks C.diagonal base.diagonal K n m ↔ m ≤ n-k) ∧
      ∃ (b : ℕ) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n → ∃ (r : ℕ) (K : Register r),
        r ≤ b ∧ PairwiseAux K ∧ information K ≤ A * √(n:ℝ) ∧
        (∀ m, fixedBlocks C.diagonal base.diagonal K n m ↔ m < n) ∧
        ∀ {U : Type} [Fintype U] [DecidableEq U] (T : Fin 2 → Matrix U U ℂ),
          (∀ i, IsQuantumState (T i)) → (∀ i j, 0 < ((T i * T j).trace).re) →
          ∀ m, fixedBlocks (fun i => C.diagonal i ⊗ₖ T i)
            (fun i => base.diagonal i ⊗ₖ T i) K n m ↔ m < n := by
  obtain ⟨B,a,hb,ha,ha',h,hu,_,lim⟩ := GaussianCuts.concrete_limit k hk
  let C := spread B a hb ha ha'
  have g : log (sqrt (base.variance 0 / C.variance 0)) = cost*((k:ℝ)-1/2) := by
    rw [base_var,show C.variance 0 = target k from hu,target_eq]
  exact ⟨B,a,hb,ha,ha',h,hu,lim,(ordinary_max h cost_pos k hk g).and
    (least_dimension h cost_pos cost_small k hk g),bounded_max h cost_pos k hk g,
    uniform_delivery h cost_pos⟩

open QuantumCat in
theorem qubit {C D : Step} {J : ℝ} (h : Contact C D J) (hj : 0 < J) :
    let X : Fin 2 → Matrix (C.I × Fin 2) (C.I × Fin 2) ℂ := fun i => C.diagonal i ⊗ₖ binaryCatKubit i
    let Y : Fin 2 → Matrix (D.I × Fin 2) (D.I × Fin 2) ℂ := fun i => D.diagonal i ⊗ₖ binaryCatKubit i
    X 0 * X 1 ≠ X 1 * X 0 ∧ Y 0 * Y 1 ≠ Y 1 * Y 0 ∧
    eventualRates (plainBlocks X Y) = Set.Ico 0 1 ∧
    ∀ n : ℕ, 0 < n → ∀ m, (∃ (r : ℕ) (K : Register r), PairwiseAux K ∧
      fixedBlocks X Y K n m) ↔ m < n := by
  obtain ⟨_,_,_,_,q,ne,_⟩ := bit_activation
  have t := faithful_aux_pairwise q
  exact ⟨preserve_noncommuting ne C,preserve_noncommuting ne D,
    (joint_rates h hj t.2.1 t.2.2).1,fun _ hn => joint_iff h hj t.2.1 t.2.2 hn⟩

end CommonReturn
