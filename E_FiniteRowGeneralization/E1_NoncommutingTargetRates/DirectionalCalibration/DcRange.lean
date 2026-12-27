import DcMix
import DcInitial

namespace DirectionalCalibration
open Matrix BlockDiagMemory QuantumCommon QCert
open scoped Kronecker

variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {X : T → Sq I} {Y : T → Sq J}
    {m : T → (Unit ⊕ T) → ℝ} {u δ : ℝ} {Z : T → Sq J}

theorem right_factor {A B : Sq I}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ C : Sq I, A = B * C := by
  have hc (j : I) : ∃ v : I → ℂ, B *ᵥ v = A.col j :=
    h ⟨Pi.single j 1, Matrix.mulVec_single_one A j⟩
  choose v hv using hc
  exact ⟨Matrix.of fun i j => v j i, Matrix.ext fun i j => (congrFun (hv j) i).symm⟩

theorem tensor_le_range {A B : Sq I} {C D : Sq J}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin)
    (g : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin) :
    LinearMap.range (A ⊗ₖ C).mulVecLin ≤ LinearMap.range (B ⊗ₖ D).mulVecLin := by
  obtain ⟨R,rfl⟩ := right_factor h
  obtain ⟨S,rfl⟩ := right_factor g
  rw [mul_kronecker_mul,mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

omit [DecidableEq I] in
theorem blend_range (hm : BasisLaw X m) (i : T) (v : ℝ) :
    LinearMap.range (diagLaw (Blend m v i)).mulVecLin ≤
      LinearMap.range (diagLaw (m i)).mulVecLin := by
  apply diag_range
  rintro (a|j) h
  · cases a
    exact (hm.2.2.1 i).ne'
  by_cases he : j = i
  · subst j
    exact (hm.2.2.2 i i).mpr le_rfl
  · intro hz
    exact h (by simp [he,hz])

omit [DecidableEq I] in
theorem miss_range (hm : BasisLaw X m) (i : T) :
    LinearMap.range (Matrix.single (Sum.inl () : Unit ⊕ T) (Sum.inl () : Unit ⊕ T) (1 : ℂ)).mulVecLin ≤
      LinearMap.range (diagLaw (m i)).mulVecLin := by
  let z : Unit ⊕ T := .inl ()
  have hn : (m i z : ℂ) ≠ 0 := by exact_mod_cast (hm.2.2.1 i).ne'
  rintro _ ⟨x,rfl⟩
  refine ⟨Pi.single z (x z / (m i z : ℂ)),?_⟩
  rw [mulVecLin_apply,diagLaw,diagonal_mulVec_single,mul_div_cancel₀ _ hn,
    mulVecLin_apply,single_mulVec,one_mul]
  rfl

omit [DecidableEq I] in
theorem row_fix_range (hm : BasisLaw X m)
    (hz : ∀ i, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    (i : T) (u δ : ℝ) :
    LinearMap.range (RowFix m Y u δ Z i).mulVecLin ≤
      LinearMap.range (diagLaw (m i) ⊗ₖ Y i).mulVecLin := by
  have hsub : LinearMap.range (Y i - δ • Z i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin := by
    rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply,sub_mulVec,smul_mulVec]
    exact Submodule.sub_mem _ ⟨v,rfl⟩ (Submodule.smul_of_tower_mem _ _ (hz i ⟨v,rfl⟩))
  rintro _ ⟨v,rfl⟩
  dsimp only
  rw [mulVecLin_apply,sub_mulVec,add_mulVec,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ⟨v,rfl⟩
    (Submodule.sub_mem _ ?_ ?_)) (Submodule.smul_of_tower_mem _ _ ?_))
    (Submodule.smul_of_tower_mem _ _ ?_)
  · exact tensor_le_range (blend_range hm i u) (le_refl _) ⟨v,rfl⟩
  · exact tensor_le_range (blend_range hm i 0) (le_refl _) ⟨v,rfl⟩
  · exact tensor_le_range (blend_range hm i u) (hz i) ⟨v,rfl⟩
  · exact tensor_le_range (miss_range hm i) hsub ⟨v,rfl⟩

omit [DecidableEq I] in
theorem reset_range (hm : BasisLaw X m)
    (hs : ∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin)
    (hz : ∀ i, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hinv : IsUnit (Win (Blend m u)).det) (t : T) :
    LinearMap.range (ResetRows m Y u δ Z t).mulVecLin ≤
      LinearMap.range (diagLaw (m t) ⊗ₖ Y t).mulVecLin := by
  let R (i j : T) := LinearMap.range (X j).mulVecLin ≤ LinearMap.range (X i).mulVecLin
  have hp := calib_inverse_pattern R (fun _ => le_rfl)
    (fun _ _ _ hij hjk => hjk.trans hij) (Win (Blend m u)) hinv
    (fun i j => ((blend_law hm hu).2.2.2 i j).mp)
  apply calib_sum_range
  intro i
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply,smul_mulVec]
  by_cases he : (Win (Blend m u))⁻¹ t i = 0
  · rw [he,Complex.ofReal_zero,zero_smul]
    exact Submodule.zero_mem _
  have h := hp t i he
  have hd : LinearMap.range (diagLaw (m i)).mulVecLin ≤
      LinearMap.range (diagLaw (m t)).mulVecLin := by
    apply diag_range
    rintro (a|j) ha
    · cases a
      exact (hm.2.2.1 t).ne'
    exact (hm.2.2.2 t j).mpr (((hm.2.2.2 i j).mp ha).trans h)
  exact Submodule.smul_mem _ _ (tensor_le_range hd (hs i t h) (row_fix_range hm hz i u δ ⟨v,rfl⟩))

end DirectionalCalibration
