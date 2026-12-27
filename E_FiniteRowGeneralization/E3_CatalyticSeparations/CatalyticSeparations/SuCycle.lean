import AuxiliaryChoice

/-! Both slots of the two-step cycle can be prepared from the same two-copy block. -/
namespace CatSep
open QuantumCommon Matrix QCert BlockDiagMemory
open scoped Kronecker

section Slots
variable {r a b : ℕ} {U : Fin r → Sq (Fin a)} {V : Fin r → Sq (Fin b)}

/-- Split the source at a position chosen separately for each slot. -/
private theorem slot_of_split (j : Fin 2) {p q : ℕ}
    (f : plainBlocks U U p (1-j.val)) (g : plainBlocks U V q j.val) :
    Exact (fun i => tensorPowerMat (U i) (p+q))
      (fun i => ZeroInterDuality.cyclicSlotState U V 2 i j) := by
  obtain ⟨Φ, hΦ⟩ := exact_kron f g
  let e := ((wordIndex a (1-j.val)).prodCongr (wordIndex b j.val)).trans finProdFinEquiv
  apply (common_relabel_iff (Equiv.refl _) e
    (fun i => tensorPowerMat (U i) (p+q))
    (fun i => ZeroInterDuality.cyclicSlotState U V 2 i j)).mpr
  refine ⟨relabel (splitWord _ p q) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  change (relabel (splitWord _ p q) (Equiv.refl _) Φ).apply (tensorPowerMat (U i) (p+q)) = _
  rw [tensor_split, relabel_apply, hΦ]
  change tensorPowerMat (U i) (1-j.val) ⊗ₖ tensorPowerMat (V i) j.val =
    (ZeroInterDuality.matTensor (ZeroInterDuality.matTensorPow (U i) (1-j.val))
      (ZeroInterDuality.matTensorPow (V i) j.val)).submatrix e e
  rw [← zero_power_word, ← zero_power_word]
  ext x y : 1
  simp only [e, kroneckerMap_apply, Matrix.submatrix_apply, Equiv.trans_apply,
    ZeroInterDuality.matTensor, Matrix.of_apply, Equiv.symm_apply_apply]
  rfl

private theorem slot_two (hu : ∀ i, IsQuantumState (U i)) (hv : ∀ i, IsQuantumState (V i))
    (h : plainBlocks U V 2 2) (j : Fin 2) :
    Exact (fun i => tensorPowerMat (U i) 2)
      (fun i => ZeroInterDuality.cyclicSlotState U V 2 i j) := by
  fin_cases j
  · exact slot_of_split (U := U) (V := V) 0 (p := 2) (q := 0)
      (discard_power U (fun i => (hu i).2) (by decide))
      (exact_empty U V (fun i => (hu i).2) 0)
  · exact slot_of_split (U := U) (V := V) 1 (p := 0) (q := 2)
      (exact_empty U U (fun i => (hu i).2) 0)
      (exact_trans h (discard_power V (fun i => (hv i).2) (by decide)))

private theorem half_sum {I J L : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {X : L → Sq I} (Z : Fin 2 → L → Sq J)
    (hz : ∀ j, Exact X (Z j)) :
    Exact X (fun i => ((1 / ((2:ℕ) : ℝ) : ℝ) : ℂ) • ∑ j, Z j i) := by
  obtain ⟨Φ, hΦ⟩ := hz 0
  obtain ⟨Ψ, hΨ⟩ := hz 1
  refine ⟨CPTPMap.convexComb Φ Ψ (1/2) (by norm_num) (by norm_num), fun i => ?_⟩
  dsimp only
  rw [CPTPMap.convexComb_apply, hΦ, hΨ, Fin.sum_univ_two, smul_add,
    show (1:ℝ) - 1/2 = 1/2 by norm_num]
  norm_num

theorem cycle_prepare (hu : ∀ i, IsQuantumState (U i)) (hv : ∀ i, IsQuantumState (V i))
    (h : plainBlocks U V 2 2) :
    Exact (fun i => tensorPowerMat (U i) 2) (ZeroInterDuality.cyclicShiftCatalyst U V 2) := by
  let D := ZeroInterDuality.cyclicBlockDim a b 2
  let W := ZeroInterDuality.blockIso D
  apply half_sum (fun j i => W j * ZeroInterDuality.cyclicSlotState U V 2 i j * (W j)ᴴ)
  intro j
  obtain ⟨Ψ, e⟩ := mean_push_channel (W j) (ZeroInterDuality.blockIso_conjTranspose_mul_self D j)
  exact exact_trans (slot_two hu hv h j) ⟨Ψ, fun i => e _⟩

end Slots

variable {X : Fin 3 → Sq (Fin 3)} {Y : Fin 3 → Sq (Fin 2)}

/-- A two-copy conversion both prepares the cyclic auxiliary and enables its exact return. -/
theorem cycleTwo (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : plainBlocks X Y 2 2) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (K : Fin 3 → Sq G),
      (∀ i, IsQuantumState (K i)) ∧ Exact (fun i => tensorPowerMat (X i) 2) K ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  let K := ZeroInterDuality.cyclicShiftCatalyst X Y 2
  have hc : ∀ i, IsQuantumState (K i) := (zero_valid_iff K).mp
    (ZeroInterDuality.isValidExperiment_cyclicShiftCatalyst
      ((zero_valid_iff X).mpr hx) ((zero_valid_iff Y).mpr hy) (by decide))
  exact ⟨_, inferInstance, inferInstance, K, hc, cycle_prepare hx hy h, cyclic_return (by decide) h⟩

end CatSep
