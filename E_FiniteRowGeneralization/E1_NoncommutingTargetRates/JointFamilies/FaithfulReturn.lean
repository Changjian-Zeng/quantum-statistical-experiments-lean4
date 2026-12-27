import SharedBlocks
import QuantumCommon.Policies
import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Filter
open scoped MatrixOrder ComplexOrder Kronecker

variable {h a b c n : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}

/-- A finite positive definite auxiliary experiment is returned in product
with the target, by the same channel for every row. -/
def FaithfulReturn (X : Fin h → Sq (Fin a)) (Y : Fin h → Sq (Fin b)) : Prop :=
  ∃ c : ℕ, ∃ K : Fin h → Sq (Fin c), FaithfulAux K ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)

theorem cyclic_sum_positive (D : Fin n → ℕ) (M : ∀ j, Sq (Fin (D j)))
    (p : ∀ j, (M j).PosDef) :
    (ZeroInterDuality.directSumMat D M).PosDef := by
  have s := (zero_psd_iff _).mp (ZeroInterDuality.isPSD_directSumMat
    (D:=D) (M:=M) (fun j => (zero_psd_iff _).mpr (p j).posSemidef))
  choose L he using fun j => (p j).isUnit.exists_left_inv
  have e : ZeroInterDuality.directSumMat D L * ZeroInterDuality.directSumMat D M = 1 := by
    rw [ZeroInterDuality.directSumMat_mul]
    simp only [ZeroInterDuality.directSumMat,he,Matrix.mul_one,
      ZeroInterDuality.sum_blockIso_mul_conjTranspose]
  apply s.posDef_iff_mulVec_injective.mpr
  intro u v huv
  have f := congrArg (ZeroInterDuality.directSumMat D L).mulVec huv
  simpa only [Matrix.mulVec_mulVec,e,Matrix.one_mulVec] using f

theorem cyclic_word_positive {A : Sq (Fin a)} (p : A.PosDef) (n : ℕ) :
    (ZeroInterDuality.matTensorPow A n).PosDef := by
  have q := (tensorPowerMat_posDef p n).submatrix (wordIndex a n).symm.injective
  rw [← zero_power_word] at q
  have undo (U : Sq (Fin (a^n))) :
      (U.submatrix (wordIndex a n) (wordIndex a n)).submatrix
        (wordIndex a n).symm (wordIndex a n).symm = U := by
    ext i j
    simp
  rwa [undo] at q

theorem cyclic_slot_positive (hx : ∀ i, IsFaithfulState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (n : ℕ) (i : Fin h) (j : Fin n) :
    (ZeroInterDuality.cyclicSlotState X Y n i j).PosDef := by
  have p := cyclic_word_positive (hx i).1 (n-1-j.val)
  have q := cyclic_word_positive (hy i).1 j.val
  exact (p.kronecker q).submatrix finProdFinEquiv.symm.injective

theorem cyclic_auxiliary (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i)) (hn : 0 < n) :
    FaithfulAux (ZeroInterDuality.cyclicShiftCatalyst X Y n) := by
  have vx := (zero_valid_iff X).mpr (fun i => ⟨(hx i).1.posSemidef,(hx i).2⟩)
  have vy := (zero_valid_iff Y).mpr (fun i => ⟨(hy i).1.posSemidef,(hy i).2⟩)
  refine ⟨ZeroInterDuality.cyclicCatalystDim_pos ha hb hn,fun i => ⟨?_,
    (ZeroInterDuality.isValidExperiment_cyclicShiftCatalyst vx vy hn i).2⟩⟩
  have p := cyclic_sum_positive _ (ZeroInterDuality.cyclicSlotState X Y n i)
    (cyclic_slot_positive hx hy n i)
  have pos : 0 < ((1 / (n:ℝ) : ℝ) : ℂ) :=
    Complex.pos_iff.mpr ⟨one_div_pos.mpr (Nat.cast_pos.mpr hn),rfl⟩
  exact p.smul pos

theorem cyclic_product (A : Sq (Fin a)) (C : Sq (Fin c)) :
    (ZeroInterDuality.matTensor A C).submatrix finProdFinEquiv finProdFinEquiv = A ⊗ₖ C := by
  ext i j : 1
  simp only [Matrix.submatrix_apply,ZeroInterDuality.matTensor,Matrix.of_apply,
    Equiv.symm_apply_apply,kroneckerMap_apply]

theorem cyclic_return (hn : 0 < n) (step : plainBlocks X Y n n) :
    Exact (fun i => X i ⊗ₖ ZeroInterDuality.cyclicShiftCatalyst X Y n i)
      (fun i => Y i ⊗ₖ ZeroInterDuality.cyclicShiftCatalyst X Y n i) := by
  obtain ⟨Φ,e⟩ := (zero_block_iff X Y n n).mpr step
  let K := ZeroInterDuality.cyclicShiftCatalyst X Y n
  let Ψ := ZeroInterDuality.cyclicShiftCPTP hn Φ
  have h : Exact (ZeroInterDuality.expTensor X K) (ZeroInterDuality.expTensor Y K) :=
    ⟨{ krausLen := Ψ.r, kraus := Ψ.K, trace_preserving := Ψ.trace_preserving },
      fun i => ZeroInterDuality.cyclicShiftCPTP_apply hn Φ e i⟩
  have v := (common_relabel_iff finProdFinEquiv finProdFinEquiv
    (ZeroInterDuality.expTensor X K) (ZeroInterDuality.expTensor Y K)).mp h
  simp only [ZeroInterDuality.expTensor,cyclic_product] at v
  exact v

theorem faithful_return_of_equal (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hn : 0 < n) (step : plainBlocks X Y n n) : FaithfulReturn X Y :=
  ⟨_,_,cyclic_auxiliary ha hb hx hy hn,cyclic_return hn step⟩

theorem faithful_return_of_gain (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    {n m : ℕ} (hn : 0 < n) (hm : n < m) (step : plainBlocks X Y n m) :
    (∀ᶠ j : ℕ in atTop, plainBlocks X Y j j) ∧ FaithfulReturn X Y := by
  have px : ∀ i, IsQuantumState (X i) := fun i => ⟨(hx i).1.posSemidef,(hx i).2⟩
  have py : ∀ i, IsQuantumState (Y i) := fun i => ⟨(hy i).1.posSemidef,(hy i).2⟩
  exact ⟨eventual_equal_of_gain px py hn hm step,
    faithful_return_of_equal ha hb hx hy hn
      (exact_trans step (discard_power Y (fun i => (hy i).2) hm.le))⟩

end QuantumCommon
