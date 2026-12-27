import RowLists
import QuantumCommon.Pairs

noncomputable section
namespace RowLists
open QuantumCommon BlockDiagMemory Matrix CatalystCenterPetz QuantumErasure
open scoped Kronecker ComplexOrder MatrixOrder ENNReal Classical
set_option maxHeartbeats 1600000
variable {T A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def kernel (x : T → A → ℝ) (y : T → B → ℝ) :=
  ∃ K : B → A → ℝ, (∀ j i, 0 ≤ K j i) ∧ (∀ i, ∑ j, K j i = 1) ∧
    ∀ t j, ∑ i, K j i * x t i = y t j

theorem kernel_iff (x : T → A → ℝ) (y : T → B → ℝ) :
    Exact (fun i => diagLaw (x i)) (fun i => diagLaw (y i)) ↔ kernel x y := by
  constructor
  · rintro ⟨Φ,h⟩
    obtain ⟨E,p,u,v⟩ := effects_of_channel Φ
    refine ⟨fun j i => (E j i i).re,fun j i => (Complex.nonneg_iff.mp
      ((p j).diag_nonneg (i:=i))).1,fun i => ?_,fun t j => ?_⟩
    · simpa [Matrix.sum_apply,Complex.re_sum] using congrArg (fun M => (M i i).re) u
    have a := v (diagLaw (x t)) j
    rw [h t] at a
    simpa [diagLaw,Matrix.trace,Matrix.diag_apply,Complex.re_sum,
      Matrix.mul_diagonal] using congrArg Complex.re a
  rintro ⟨K,p,u,v⟩
  obtain ⟨Φ,h⟩ := stochastic_channel K p u
  exact ⟨Φ,fun i => by simpa only [diagLaw,v] using h (x i)⟩

def stochastic (x : T → A → ℝ) (y : T → B → ℝ) (n m : ℕ) :=
  kernel (fun i => law (x i) n) (fun i => law (y i) m)

theorem stochastic_eq (x : T → A → ℝ) (y : T → B → ℝ) :
    plainBlocks (fun i => diagLaw (x i)) (fun i => diagLaw (y i)) = stochastic x y := by
  funext n m
  apply propext
  simpa only [plainBlocks,stochastic,diagLaw,law_diag] using
    kernel_iff (fun i => law (x i) n) (fun i => law (y i) m)

def letters (x : T → A → ℝ) (a : A) := {t | x t a ≠ 0}

theorem letters_iff (x : T → A → ℝ) (L : Set T) :
    Allowed (fun t => diagLaw (x t)) L ↔ ∃ a, L ⊆ letters x a := by
  constructor
  · rintro ⟨U,V,⟨v,w,p,q,h⟩,rfl⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨a,fun i hi (z : x i a = 0) => ha ?_⟩
    rcases hi with u|u
    · obtain ⟨b,hb⟩ := p i u
      change diagLaw (x i) *ᵥ b = v at hb
      rw [← hb]
      simp [diagLaw,mulVec_diagonal,z]
    obtain ⟨b,hb⟩ := q i u
    change diagLaw (x i) *ᵥ b = w at hb
    rw [← hb]
    simp [diagLaw,mulVec_diagonal,z]
  rintro ⟨a,ha⟩
  let e : A → ℂ := Pi.single a 1
  refine ⟨L,∅,⟨e,e,?_,by simp [InCommon],by simp [e,dotProduct,Pi.single_apply]⟩,
    (Set.union_empty L).symm⟩
  intro t ht
  have hx : (x t a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha ht)
  refine ⟨(Pi.single a (x t a : ℂ)⁻¹ : A → ℂ),?_⟩
  change diagLaw (x t) *ᵥ _ = e
  ext i
  by_cases hi : i = a
  · subst i
    simp [diagLaw,mulVec_diagonal,e,hx]
  simp [diagLaw,mulVec_diagonal,e,hi]

variable [Fintype T]

theorem one_sample (x : T → A → ℝ) (sx : ∀ t, ∑ a, x t a = 1)
    (Y : T → Matrix B B ℂ) (n m : ℕ)
    (h : ∀ j, task (fun t => diagLaw (x t)) Y j n m) :
    plainBlocks (fun t => diagLaw (x t)) Y (n+1) m := by
  let X := fun t => diagLaw (x t)
  choose j hj using fun a => extend ((letters_iff x (letters x a)).2 ⟨a,Set.Subset.rfl⟩)
  unfold task plainBlocks Exact at h
  choose M hM using h
  obtain ⟨Φ,hΦ⟩ := controlled (fun w : Fin 1 → A => M (j (w 0)))
  refine ⟨relabel (splitWord A n 1) (Equiv.refl _) Φ,fun i => ?_⟩
  dsimp only
  rw [tensor_split,relabel_apply,hΦ]
  let Q := tensorPowerMat (Y i) m
  change ∑ w, tensorPowerMat (X i) 1 w w • (M (j (w 0))).apply (tensorPowerMat (X i) n) = Q
  calc
    _ = ∑ w, tensorPowerMat (X i) 1 w w • Q := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h0 : x i (w 0) = 0
      · simp [X,diagLaw,law_diag,law,h0]
      exact congrArg (fun z => tensorPowerMat (X i) 1 w w • z) (hM _ ⟨i,hj _ h0⟩)
    _ = Q := by
      rw [← Finset.sum_smul]
      change (tensorPowerMat (X i) 1).trace • Q = Q
      rw [tensorPowerMat_trace]
      simp [X,diagLaw,trace_diagonal,← Complex.ofReal_sum,sx]

theorem classical_rate (x : T → A → ℝ) (y : T → B → ℝ)
    (hx : ∀ i a, 0 ≤ x i a) (sx : ∀ i, ∑ a, x i a = 1)
    (hy : ∀ i b, 0 ≤ y i b) (sy : ∀ i, ∑ b, y i b = 1) :
    asymptoticRateOf (stochastic x y) =
      ⨅ j : Family (fun i => diagLaw (x i)),
        sSup (ENNReal.ofReal '' blockSlopes
          (stochastic (fun i : j.val => x i) (fun i : j.val => y i))) := by
  rw [← stochastic_eq,ordinary _ _ (fun i => diagonal_state _ (hx i) (sx i))
    (fun i => diagonal_state _ (hy i) (sy i))]
  apply iInf_congr
  intro j
  rw [← stochastic_eq]
  exact rate_eq_blocks (plain_stable _ _ (fun i => (diagonal_state _ (hx i) (sx i)).2)
    (fun i => (diagonal_state _ (hy i) (sy i)).2))

end RowLists
