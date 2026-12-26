import QuantumFlags.SeparationBundle
import QuantumCommon.FullDistinction
import QuantumCommon.OverlapYield
import FlagOverlap

noncomputable section
namespace FlagCriteria
open Matrix QuantumFlags QuantumCommon QuantumCat QuantumCritical
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 900000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- The second target is fixed. The first target remains a normalized state. -/
def Approximate (P : Matrix O O ℂ → Prop) (U : Matrix O O ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T : Matrix O O ℂ, T.PosSemidef ∧ T.trace = 1 ∧
    (CFC.abs (T-U)).trace.re / 2 ≤ δ ∧ P T

theorem same_support (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v : I → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    (HasPureReturn X Y U V ↔ HasClassicalReturn X Y U V) ∧
    (Approximate (fun T => HasPureReturn X Y T V) U ↔
     Approximate (fun T => HasClassicalReturn X Y T V) U) := by
  refine ⟨same_kernel_iff X Y U V hx hy ker tx ty tu tv,?_⟩
  constructor
  · intro h δ hδ
    obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
    exact ⟨T,hT,tT,d,(same_kernel_iff X Y T V hx hy ker tx ty tT tv).mp e⟩
  · intro h δ hδ
    obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
    exact ⟨T,hT,tT,d,classical_to_pure _ _ _ _ e⟩

def Stable : Prop :=
  ZeroInterDuality.IsFaithfulExperiment flatSource ∧
  ZeroInterDuality.IsFaithfulExperiment flatTarget ∧
  flatSource 0 * flatSource 1 ≠ flatSource 1 * flatSource 0 ∧
  flatTarget 0 * flatTarget 1 ≠ flatTarget 1 * flatTarget 0 ∧
  (∀ n, 178 ≤ n → ZeroInterDuality.ExactConvertible
    (ZeroInterDuality.expTensorPow flatSource n) (ZeroInterDuality.expTensorPow flatTarget n)) ∧
  26 / 25 ≤ ZeroInterDuality.asymptoticExactRate flatSource flatTarget ∧
  ZeroInterDuality.CatalyticConvertible flatSource flatTarget ∧
  ¬ HasPureReturn (flatSource 0) (flatSource 1) (flatTarget 0) (flatTarget 1) ∧
  ∀ (D : Type) [Fintype D] [DecidableEq D],
    ¬ Approximate (fun T => HasPureReturn (flatSource 0) (flatSource 1)
        T (zeroPad D (flatTarget 1))) (zeroPad D (flatTarget 0)) ∧
    ¬ Approximate (fun T => HasClassicalReturn (flatSource 0) (flatSource 1)
        T (zeroPad D (flatTarget 1))) (zeroPad D (flatTarget 0))

theorem stable_return : Stable := by
  obtain ⟨x,y,hx,hy,_,_,_,r,e,_,_,a,_,b,g⟩ := separation_bundle
  refine ⟨x,y,hx,hy,e,r,a,b,fun D _ _ => ?_⟩
  have hp : 0 < 10 * eta := by norm_num [eta]
  constructor
  · intro h
    obtain ⟨T,hT,tT,d,ok⟩ := h _ hp
    exact g D T hT tT d ok
  · intro h
    obtain ⟨T,hT,tT,d,ok⟩ := h _ hp
    exact g D T hT tT d (classical_to_pure _ _ _ _ ok)

/-- The same noncommuting two dimensional register works for every equal length.
Every successful register at length one is noncommuting. -/
def Activated : Prop :=
  FaithfulAux binaryCatKubit ∧
  binaryCatKubit 0 * binaryCatKubit 1 ≠ binaryCatKubit 1 * binaryCatKubit 0 ∧
  (∀ n, fixedBlocks binaryCatX4 binaryCatY4 binaryCatKubit n n) ∧
  (∀ n, plainBlocks binaryCatX4 binaryCatY4 n n ↔ n ≠ 1) ∧
  ∀ d (K : QuantumCat.Experiment 2 d), PairwiseAux K →
    fixedBlocks binaryCatX4 binaryCatY4 K 1 1 → K 0 * K 1 ≠ K 1 * K 0 ∧ 2 ≤ d

theorem activated_return : Activated := by
  obtain ⟨_,_,_,_,h,nc,_,all⟩ := bit_activation
  exact ⟨h,nc,all,bit_plain_iff,fun _ K => bit_one_requires_noncommuting K⟩

def Fibers : Prop :=
  (∀ n m : ℕ, 1 ≤ n → (plainBlocks X5 Y5 n m ↔ plainBlocks X14 Y14 n m)) ∧
  (∀ n m : ℕ, 1 ≤ n → (fixedBlocks X5 Y5 K2 n m ↔ m ≤ n)) ∧
  (∀ d (K : QuantumCritical.Experiment 2 d), PairwiseAux K →
    ∀ n m : ℕ, 1 ≤ n → (fixedBlocks X14 Y14 K n m ↔ m < n)) ∧
  IsGreatest (eventualRates (fixedBlocks X5 Y5 K2)) (1:ℝ) ∧
  ∀ d (K : QuantumCritical.Experiment 2 d), PairwiseAux K →
    IsLUB (eventualRates (fixedBlocks X14 Y14 K)) (1:ℝ) ∧
    ¬ EventuallyFloor (fixedBlocks X14 Y14 K) 1

theorem fibers_return : Fibers :=
  ⟨same_yield_distinct_endpoints.1,fixed_five_iff,
   fun _ K hk => overlap_fourteen_iff K hk,fixed_five_endpoint,
   fun _ K hk => (overlap_fourteen_endpoint K hk).2⟩

/-- Dimension and overlap are recorded separately. The overlap statement
computes the two-letter candidates without assuming a conversion for them. -/
theorem restricted (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v : I → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    (HasPureReturn X Y U V ↔ HasClassicalReturn X Y U V) ∧
    (Approximate (fun T => HasPureReturn X Y T V) U ↔
     Approximate (fun T => HasClassicalReturn X Y T V) U) ∧
    Stable ∧ Activated ∧ Fibers ∧
    (∀ t, BlockDiagMemory.IsFaithfulState (diagonalPair (bias t))) ∧
    (∀ A : ℝ, 0 ≤ A → Filter.Tendsto
      (fun n : ℕ => loss (A*Real.sqrt (n:ℝ)/2) / Real.sqrt (n:ℝ))
        Filter.atTop (nhds (A/2))) := by
  obtain ⟨a,b⟩ := same_support X Y U V hx hy ker tx ty tu tv
  exact ⟨a,b,stable_return,activated_return,fibers_return,bias_state,fun _ h => loss_limit h⟩

end FlagCriteria
