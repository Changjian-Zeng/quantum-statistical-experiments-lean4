import QuantumCommon.IndexEntireFrameMinimum

/-! A single faithful auxiliary works simultaneously for all feasible
block lengths, independently of the systems and of the channel. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {K τ : Type} [Fintype K] [DecidableEq K] {D : τ → Sq K}

private theorem index_substitute_normalize (i : τ) (hd : ∀ t, IsQuantumState (D t))
    (hc : IndexCommon D) :
    ∃ A : Sq K, IsQuantumState A ∧ indexSubstitute D i A ∧
      (∀ j, supportedIn A (D j)) ∧
      ∀ C : Sq K, C.PosSemidef → (∀ j, supportedIn C (D j)) → supportedIn C A := by
  obtain ⟨M,hm,hM,hs,hglb⟩ := index_substitute_intersect_all i hd
  obtain ⟨C,hC,ht,hD⟩ := hc
  have hne : C ≠ 0 := by
    intro h
    rw [h,trace_zero,Complex.zero_re] at ht
    exact lt_irrefl _ ht
  have hp := domain_trace_pos hm
    (domain_nonzero hC hm (hglb C hC (fun j => domain_of_le (hD j))) hne)
  obtain ⟨A,hA,e⟩ := order_normalize hm hp rfl
  have hAM : supportedIn A M :=
    domain_of_scaled hp (by rw [e,sub_self]; exact PosSemidef.zero)
  have hMA : supportedIn M A := by
    have h := domain_scale hp (B := A) (domain_of_le (by rw [sub_self]; exact PosSemidef.zero))
    rwa [e] at h
  refine ⟨A,hA,?_,fun j => domain_trans hAM (hs j),
    fun B hb hl => domain_trans (hglb B hb hl) hMA⟩
  intro I J _ _ X Y hx hy hj T hT
  have he := hM hx hy hj T hT
  rw [← e, kronecker_smul, kronecker_smul, map_smul] at he
  exact smul_right_injective _ (show (M.trace.re : ℂ) ≠ 0 by exact_mod_cast hp.ne') he

theorem index_substitute_same (hd : ∀ t, IsQuantumState (D t))
    (hc : IndexCommon D) :
    ∃ A : τ → Sq K, (∀ i, IsQuantumState (A i)) ∧ (∀ i, indexSubstitute D i (A i)) ∧
      (∀ i j, supportedIn (A i) (A j)) ∧ (∀ i j, supportedIn (A i) (D j)) ∧
      ∀ C : Sq K, C.PosSemidef → (∀ j, supportedIn C (D j)) → ∀ i, supportedIn C (A i) := by
  choose A ha hsub hl hg using fun i => index_substitute_normalize i hd hc
  exact ⟨A,ha,hsub,fun i j => hg j (A i) (ha i).1 (hl i),hl,
    fun C hp hC i => hg i C hp hC⟩

/-- The new auxiliary depends only on the original auxiliary. It is chosen
before the input and output experiments and both tensor powers. -/
theorem index_common_reduce (u : τ) (hd : ∀ t, IsQuantumState (D t))
    (hc : IndexCommon D) :
    ∃ (H : Type) (_f : Fintype H) (_d : DecidableEq H) (_a : Nonempty H) (Z : τ → Sq H),
      (∀ i, State (Z i)) ∧ Fintype.card H ≤ Fintype.card K ∧
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        {X : τ → Sq I} {Y : τ → Sq J}, (∀ i, IsQuantumState (X i)) →
        (∀ i j, supportedIn (X i) (X j)) → (∀ i, IsQuantumState (Y i)) →
        ∀ {n m : ℕ}, fixedBlocks X Y D n m → fixedBlocks X Y Z n m := by
  obtain ⟨A,ha,hsub,hs,_,_⟩ := index_substitute_same hd hc
  obtain ⟨H,f,d,a,Z,hz,_,hle,az,za,_,_⟩ := index_support_frame u ha hs
  refine ⟨H,f,d,a,Z,hz,hle,?_⟩
  intro I J _ _ _ _ X Y hx hx' hy n m h
  apply frame_aux_change za az
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun i => ?_⟩
  exact hsub i (fun j => tensorPowerMat_isQuantumState (hx j) n)
    (fun j => tensorPowerMat_isQuantumState (hy j) m)
    (fun j => mean_domain_power (hx i).1 (hx j).1 (hx' i j) n)
    ⟨T.toLinearMap,fun _ hp => T.apply_posSemidef hp,T.apply_trace⟩ hT

end QuantumCommon
