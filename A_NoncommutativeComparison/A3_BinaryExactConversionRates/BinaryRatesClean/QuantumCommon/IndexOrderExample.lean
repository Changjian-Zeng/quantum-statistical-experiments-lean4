import QuantumCommon.IndexOrderFlip
import QuantumCommon.Positive

/-! The same reversible channel gives both exact assisted conversions,
although no ordinary block can produce a single output copy. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 250000

variable {τ I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private def indexStarLetter (I : Type) : (Fin 1 → I) ≃ I :=
  ⟨fun x => x 0,fun a _ => a,fun x => funext fun i => congrArg x (Subsingleton.elim 0 i),
    fun _ => rfl⟩

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
private theorem indexStar_single (A : Sq I) (D : Sq K) :
    let e := (indexStarLetter I).prodCongr (Equiv.refl K)
    (A ⊗ₖ D).submatrix e e = tensorPowerMat A 1 ⊗ₖ D := by
  dsimp only
  ext a b
  simp [indexStarLetter,tensorPowerMat_apply]

/-- An involutive permutation that preserves every auxiliary row gives one channel
for both block directions in the original word coordinates. -/
theorem indexOrder_involution_channel (X Y : τ → Sq I) (D : τ → Sq K)
    (e : Equiv.Perm (I × K)) (hi : Function.Involutive e)
    (h : ∀ i, (X i ⊗ₖ D i).submatrix e e = Y i ⊗ₖ D i) :
    ∃ T : CPTPMap ((Fin 1 → I) × K) ((Fin 1 → I) × K),
      (∀ i, T.apply (tensorPowerMat (X i) 1 ⊗ₖ D i) = tensorPowerMat (Y i) 1 ⊗ₖ D i) ∧
      (∀ i, T.apply (tensorPowerMat (Y i) 1 ⊗ₖ D i) = tensorPowerMat (X i) 1 ⊗ₖ D i) := by
  let a := (indexStarLetter I).prodCongr (Equiv.refl K)
  let T := relabel (Equiv.refl _) e (CPTPMap.id (I × K))
  have he (A : Sq (I × K)) : T.apply A = A.submatrix e e := by
    simpa [T] using relabel_apply (Equiv.refl _) e (CPTPMap.id _) A
  refine ⟨relabel a a T,?_,?_⟩
  · intro i
    rw [← indexStar_single,← indexStar_single,relabel_apply,he,h]
  · intro i
    rw [← indexStar_single,← indexStar_single,relabel_apply,he,← h]
    ext x y
    simp only [submatrix_apply]
    rw [hi (a x),hi (a y)]

/-- One controlled permutation implements both conversions and restores the auxiliary. -/
theorem indexStar_channel :
    ∃ T : CPTPMap ((Fin 1 → Fin 2) × Fin 2) ((Fin 1 → Fin 2) × Fin 2),
      (∀ i, T.apply (tensorPowerMat (indexStarX i) 1 ⊗ₖ indexStarD i) =
        tensorPowerMat (indexStarY i) 1 ⊗ₖ indexStarD i) ∧
      (∀ i, T.apply (tensorPowerMat (indexStarY i) 1 ⊗ₖ indexStarD i) =
        tensorPowerMat (indexStarX i) 1 ⊗ₖ indexStarD i) :=
  indexOrder_involution_channel indexStarX indexStarY indexStarD indexStarFlip
    indexStar_involution indexStar_flip

theorem indexStar_forward : witnessBlocks 0 indexStarX indexStarY 1 1 := by
  obtain ⟨T,h,_⟩ := indexStar_channel
  exact Or.inr ⟨Fin 2,inferInstance,inferInstance,indexStarD,indexStarD_state,
    indexStarD_overlap,T,h⟩

theorem indexStar_reverse : witnessBlocks 0 indexStarY indexStarX 1 1 := by
  obtain ⟨T,_,h⟩ := indexStar_channel
  exact Or.inr ⟨Fin 2,inferInstance,inferInstance,indexStarD,indexStarD_state,
    indexStarD_overlap,T,h⟩

/-- Equal source rows cannot produce different targets at any positive output length. -/
theorem indexOrder_equal_input {X : τ → Sq I} {Y : τ → Sq K} {i j : τ}
    (hx : ∀ t, IsQuantumState (X t)) (hy : ∀ t, IsQuantumState (Y t)) (he : X i = X j)
    {n m : ℕ} (hm : 0 < m) (h : plainBlocks X Y n m) : Y i = Y j := by
  have hs := plain_stable X Y (fun t => (hx t).2) (fun t => (hy t).2)
  obtain ⟨T,hT⟩ := (plain_one_iff X Y n).mp (hs.down h hm)
  rw [← hT i,← hT j]
  simp only [he]

theorem indexStarX_equal : indexStarX 1 = indexStarX 2 :=
  congrArg bernState (show indexStarBiasX 1 = indexStarBiasX 2 by norm_num [indexStarBiasX])

theorem indexStar_impossible (n m : ℕ) (hm : 0 < m) :
    ¬ plainBlocks indexStarX indexStarY n m :=
  fun h => indexStarY_separate (indexOrder_equal_input indexStarX_state indexStarY_state
    indexStarX_equal hm h)

end QuantumCommon
