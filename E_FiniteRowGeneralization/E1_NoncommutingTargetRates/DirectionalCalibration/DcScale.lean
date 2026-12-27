import DcPositive

namespace DirectionalCalibration
open QuantumCommon Matrix QCert BlockDiagMemory Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {X : T → Sq I} {Y V : T → Sq J}
local notation "Tag" => (Unit ⊕ T)
variable {m : T → (Unit ⊕ T) → ℝ} {u δ : ℝ} {Z : T → Sq J}
local notation "Miss" => (Matrix.single (Sum.inl () : Tag) (Sum.inl ()) (1 : ℂ))
local notation "Mat" => (Matrix T T ℝ)
local notation "Args" => (ℝ × ℝ × (T → Sq J))
open scoped Matrix.Norms.L2Operator
variable [Nonempty J]

omit [Nonempty J] [DecidableEq T] in
theorem scaled_change (hy : ∀ i, IsQuantumState (Y i)) (hv : ∀ i, IsQuantumState (V i))
    (hs : ∀ i, LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (h : ∀ i, ‖Y i - V i‖ ≤ d) :
    let δ := 2 / r * d
    ∃ Z : T → Sq J, ‖Z‖ < r ∧ (∀ i, (Z i).IsHermitian) ∧ (∀ i, (Z i).trace = 0) ∧
      (∀ i, LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) ∧
      V = fun i => Y i - δ • Z i := by
  intro δ
  have hh : ‖Y-V‖ ≤ d := (pi_norm_le_iff_of_nonneg hd).mpr h
  by_cases hz : d = 0
  · have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hz ▸ hh) (norm_nonneg _)))
    refine ⟨0,by simpa,fun _ => by simp,fun _ => by simp,fun _ => by simp,?_⟩
    simp [he]
  have hd' := hd.lt_of_ne (Ne.symm hz)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ⁻¹ • (Y-V),?_,?_,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg hδ.le]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ δ⁻¹)).trans_lt ?_
    rw [inv_mul_lt_iff₀ hδ]
    unfold δ
    rw [mul_right_comm, div_mul_cancel₀ _ hr.ne']
    linarith
  · exact fun i => ((hy i).1.isHermitian.sub (hv i).1.isHermitian).smul (k := δ⁻¹) (by simp [IsSelfAdjoint])
  · intro i
    simp [trace_smul,(hy i).2,(hv i).2]
  · rintro i _ ⟨v,rfl⟩
    simp only [Pi.smul_apply,Pi.sub_apply,mulVecLin_apply,smul_mulVec,sub_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨v,rfl⟩ (hs i ⟨v,rfl⟩))
  · funext i
    simp [smul_inv_smul₀ hδ.ne']

end DirectionalCalibration
