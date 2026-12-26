import QuantumCommon.MaskShort
import QuantumCommon.RootProfile
import QuantumCommon.BinaryPTP

/-! Positive linear maps send shorted operators below the shorted output.
Trace preservation is needed only for the scalar comparison. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B V : Sq I} {C D W : Sq J} {a b : I → ℝ} {c d : J → ℝ}

theorem profile_zero_short (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ W : Sq I, W.PosSemidef ∧ (A-W).PosSemidef ∧
      LinearMap.range W.mulVecLin ≤ LinearMap.range B.mulVecLin ∧
      (∃ t : ℝ, (tiltRow B t-W).PosSemidef) ∧
      W.trace.re = commonProfile A B 0 ∧
      ∀ Z : Sq I, Z.PosSemidef → (A-Z).PosSemidef →
        LinearMap.range Z.mulVecLin ≤ LinearMap.range B.mulVecLin → (W-Z).PosSemidef := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  rw [profile_eq hv h₁ h₂ ea eb (Set.left_mem_Icc.mpr zero_le_one)]
  exact ⟨shortBlock V a b, mask_short hv h₁ h₂ ea eb⟩

theorem profile_zero_scaled_traces (ha : A.PosSemidef) (hb : B.PosSemidef) :
    IsGreatest {x : ℝ | ∃ t : ℝ, x ∈ commonTraces A (tiltRow B t)} (commonProfile A B 0) := by
  obtain ⟨W,hw,hA,_,⟨t,hB⟩,hT,hm⟩ := profile_zero_short ha hb
  rw [← hT]
  refine ⟨⟨t,W,hw,hA,hB,rfl⟩, ?_⟩
  rintro _ ⟨s,Z,hz,haz,hbz,rfl⟩
  have hh := hm Z hz haz (range_le_of_scaled_bound hz hb (t := s) hbz)
  have hi := (Complex.nonneg_iff.mp hh.trace_nonneg).1
  rwa [trace_sub, Complex.sub_re,sub_nonneg] at hi

theorem short_map (T : Sq I →ₗ[ℂ] Sq J) (hp : ∀ X, X.PosSemidef → (T X).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ea : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ)
    (eb : B = V * diagonal (fun i => (b i : ℂ)) * Vᴴ)
    (hw : IsUnit W) (hd : ∀ j, 0 ≤ d j)
    (ec : T A = W * diagonal (fun j => (c j : ℂ)) * Wᴴ)
    (ed : T B = W * diagonal (fun j => (d j : ℂ)) * Wᴴ) :
    (shortBlock W c d - T (shortBlock V a b)).PosSemidef := by
  obtain ⟨t,hz,haZ,hbZ,_⟩ := shortBlock_bounds ha hb ea eb
  have hB : B.PosSemidef := by rw [eb]; exact mask_positive V b hb
  apply short_greatest hw hd ec ed (hp _ hz)
  · simpa only [map_sub] using hp _ haZ
  · apply range_le_of_scaled_bound (hp _ hz) (hp _ hB) (t := t)
    simpa only [map_sub,map_smul] using hp _ hbZ

theorem profile_zero_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : PositiveExact (binaryRows A B) (binaryRows C D)) :
    commonProfile A B 0 ≤ commonProfile C D 0 := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨hx,hy⟩ := (binary_joint_iff Φ.act A B C D).mp hΦ
  subst C D
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  obtain ⟨W,c,d,hw,h₃,h₄,ec,ed⟩ := exists_psd_pair (Φ.positive A ha) (Φ.positive B hb)
  obtain ⟨_,_,_,_,hT⟩ := shortBlock_bounds h₁ h₂ ea eb
  obtain ⟨_,_,_,_,hU⟩ := shortBlock_bounds h₃ h₄ ec ed
  have hz := short_map Φ.act Φ.positive h₁ h₂ ea eb hw h₄ ec ed
  have hi := (Complex.nonneg_iff.mp hz.trace_nonneg).1
  rw [trace_sub, Φ.trace_eq, Complex.sub_re,sub_nonneg,hT,hU] at hi
  rw [profile_eq hv h₁ h₂ ea eb (Set.left_mem_Icc.mpr zero_le_one),
    profile_eq hw h₃ h₄ ec ed (Set.left_mem_Icc.mpr zero_le_one)]
  exact hi

theorem profile_one_swap (ha : A.PosSemidef) (hb : B.PosSemidef) :
    commonProfile A B 1 = commonProfile B A 0 := by
  obtain ⟨V,a,b,hv,h₁,h₂,ea,eb⟩ := exists_psd_pair ha hb
  rw [profile_eq hv h₁ h₂ ea eb (Set.right_mem_Icc.mpr zero_le_one),
    profile_eq hv h₂ h₁ eb ea (Set.left_mem_Icc.mpr zero_le_one)]
  unfold pressure
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul,Real.exp_log (sharedRatio_pos a b i),zero_mul,Real.exp_zero,mul_one]
  exact congrFun (shared_flip (colMass V) a b) i

theorem profile_one_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : PositiveExact (binaryRows A B) (binaryRows C D)) :
    commonProfile A B 1 ≤ commonProfile C D 1 := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨hx,hy⟩ := (binary_joint_iff Φ.act A B C D).mp hΦ
  subst C D
  rw [profile_one_swap ha hb,profile_one_swap (Φ.positive A ha) (Φ.positive B hb)]
  exact profile_zero_mono hb ha ⟨Φ,(binary_joint_iff _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

end QuantumCommon