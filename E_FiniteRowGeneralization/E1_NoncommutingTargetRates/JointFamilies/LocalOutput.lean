import TensorInterior

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {α : Type} {l : Filter α}

theorem recover_local [Fintype ι] [DecidableEq ι] [Nonempty J]
    {A : α → ι → Sq I} {B : ι → Sq I} {D W : ι → Sq J} {U : Sq J} {a : ℝ}
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : U.PosDef)
    (hw : ∀ i, IsQuantumState (W i)) (hb : Exact B D)
    (he : ∀ i, (1-a) • D i + a • U = W i)
    (hs : ∀ᶠ x in l, ∀ i, IsQuantumState (A x i))
    (hm : ∀ᶠ x in l, Exact (A x) noisyLetter)
    (hc : ∀ i, Tendsto (fun x => A x i) l (𝓝 (B i))) : ∀ᶠ x in l, Exact (A x) W := by
  obtain ⟨F,hF⟩ := hb
  let M (x : α) (i : ι) := F.apply (A x i)
  let Z (x : α) (i : ι) := a⁻¹ • (W i - (1-a) • M x i)
  have hne := ha.1.ne'
  have eq (x : α) (i : ι) : (1-a) • M x i + a • Z x i = W i := by
    dsimp only [Z]
    rw [smul_inv_smul₀ hne,add_sub_cancel]
  have hz : ∀ᶠ x in l, Exact noisyLetter (Z x) := by
    apply letter_neighborhood hu
    · filter_upwards [hs] with x hx i
      have pm : IsQuantumState (M x i) :=
        ⟨F.apply_posSemidef (hx i).1,(F.apply_trace _).trans (hx i).2⟩
      refine ⟨by simp [Z,IsHermitian,(hw i).1.isHermitian.eq,pm.1.isHermitian.eq],?_⟩
      dsimp only [Z]
      rw [trace_smul,trace_sub,trace_smul,(hw i).2,pm.2,← one_smul ℝ (1:ℂ),
        smul_smul,mul_one,← sub_smul,sub_sub_cancel,inv_smul_smul₀ hne,one_smul]
    · intro i
      have ht : Tendsto (fun x => M x i) l (𝓝 (D i)) := by
        rw [← hF]
        exact (F.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (hc i)
      have hv := ((tendsto_const_nhds (x := W i)).sub (ht.const_smul (1-a))).const_smul a⁻¹
      have hl : a⁻¹ • (W i - (1-a) • D i) = U := by
        rw [← he,add_sub_cancel_left,inv_smul_smul₀ hne]
      rw [hl] at hv
      exact hv
  filter_upwards [hm,hz] with x h p
  obtain ⟨G,hG⟩ := exact_trans h p
  obtain ⟨H,hH⟩ := RowEmission.combine F G (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel _ _)
  refine ⟨H,fun i => ?_⟩
  rw [hH,hG]
  exact eq x i

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem word_side_limit {Z : α → Sq J} {Y : Sq J} (V : Sq I) (k : ℕ)
    (hz : Tendsto Z l (𝓝 Y)) :
    Tendsto (fun x => tensorPowerMat (Z x) k ⊗ₖ V) l (𝓝 (tensorPowerMat Y k ⊗ₖ V)) := by
  have h : Continuous (fun A : Sq J => tensorPowerMat A k ⊗ₖ V) := by
    apply continuous_matrix
    intro i j
    simp only [kroneckerMap_apply,tensorPowerMat_apply]
    fun_prop
  exact (h.tendsto _).comp hz

theorem fixed_extra [Fintype ι] [Nonempty ι] [Nonempty J]
    {X : ι → Sq I} {Y : ι → Sq J} {Z : α → ι → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i)) (hz : ∀ᶠ x in l, ∀ i, IsQuantumState (Z x i))
    (hc : ∀ i, Tendsto (fun x => Z x i) l (𝓝 (Y i))) :
    ∃ c : ℕ, ∀ k : ℕ, ∀ᶠ x in l,
      Exact (fun i => tensorPowerMat (Z x i) k ⊗ₖ tensorPowerMat (X i) c)
        (fun i => tensorPowerMat (Y i) k) := by
  classical
  let r := Classical.arbitrary ι
  obtain ⟨d,hd,T,⟨p,_,ht⟩,e⟩ := shifted_preparation hx hi hy (hy r).isQuantumState
  obtain ⟨q,_,hq⟩ := faithful_preparation hx noisy_letter_faithful
    (fun i j h => congrArg _ (hi h))
  let c := max p q
  have ht' := prepared_pad hx ht (le_max_left p q)
  have hq' := prepared_pad hx hq (le_max_right p q)
  refine ⟨c,fun k => ?_⟩
  obtain ⟨a,ha,D,hD,h⟩ := interior_words (fun i => tensorPowerMat_isQuantumState (hx i) c)
    (fun i => (hy i).isQuantumState) (hy r).isQuantumState hd ht' e k
  apply recover_local ha (tensorPowerMat_posDef (hy r).1 k)
    (fun i => tensorPowerMat_isQuantumState (hy i).isQuantumState k) hD h
  · filter_upwards [hz] with x h' i
    have u := tensorPowerMat_isQuantumState (h' i) k
    have v := tensorPowerMat_isQuantumState (hx i) c
    exact ⟨u.1.kronecker v.1,by rw [trace_kronecker,u.2,v.2,one_mul]⟩
  · filter_upwards [hz] with x h'
    exact exact_trans (mean_drop_left _ _ (fun i => (tensorPowerMat_isQuantumState (h' i) k).2)) hq'
  · exact fun i => word_side_limit _ _ (hc i)

end QuantumCommon
