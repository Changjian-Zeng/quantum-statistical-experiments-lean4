import BridgeAudit
noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {x : O → Sq I} {T : Sq I}

def center_mass (x : O → Sq I) : Sq I := ∑ j, x j * (x j)ᴴ

omit [DecidableEq I] in
theorem center_expand (hx : ∀ i j, ((x i)ᴴ * x j).trace = (1:Sq O) i j)
    {Y : Sq I} (h : Y ∈ Submodule.span ℂ (Set.range x)) :
    ∑ i, ((x i)ᴴ * Y).trace • x i = Y := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨j,rfl⟩ := he
    simp [hx,Matrix.one_apply,ite_smul]
  | zero => simp
  | add u v _ _ a b =>
    simp [Matrix.mul_add,Matrix.trace_add,add_smul,Finset.sum_add_distrib,a,b]
  | smul c u _ a =>
    simp only [Matrix.mul_smul,Matrix.trace_smul,smul_assoc,← Finset.smul_sum,a]

omit [DecidableEq I] in
theorem center_commute (hx : ∀ i j, ((x i)ᴴ * x j).trace = (1:Sq O) i j)
    (ht : ∀ j, T * x j ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ j, Tᴴ * x j ∈ Submodule.span ℂ (Set.range x)) :
    T * center_mass x = center_mass x * T := by
  have l (j : O) : T * (x j * (x j)ᴴ) =
      ∑ i, ((x i)ᴴ * (T * x j)).trace • (x i * (x j)ᴴ) := by
    rw [← Matrix.mul_assoc]
    conv_lhs => rw [← center_expand hx (ht j)]
    simp only [Matrix.sum_mul, Matrix.smul_mul]
  have r (i : O) : x i * (x i)ᴴ * T =
      ∑ j, ((x i)ᴴ * (T * x j)).trace • (x i * (x j)ᴴ) := by
    rw [Matrix.mul_assoc,show (x i)ᴴ * T = (Tᴴ * x i)ᴴ by simp]
    conv_lhs => rw [← center_expand hx (hs i)]
    simp only [conjTranspose_sum,conjTranspose_smul,← Matrix.trace_conjTranspose,
      conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.mul_smul,
      Matrix.mul_assoc]
  rw [center_mass, Matrix.mul_sum,Matrix.sum_mul]
  simp only [l,r]
  rw [Finset.sum_comm]

omit [DecidableEq I] in
theorem center_trace (hx : ∀ i j, ((x i)ᴴ * x j).trace = (1:Sq O) i j) :
    (center_mass x).trace = (Fintype.card O : ℂ) := by
  have tr (j : O) : (x j * (x j)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm,hx,Matrix.one_apply_eq]
  simp [center_mass,Matrix.trace_sum,tr]

omit [DecidableEq O] in
theorem center_pos (h : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x)) :
    (center_mass x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨by simp [Matrix.IsHermitian,center_mass,conjTranspose_sum],?_⟩
  intro v hv
  have nz : ∃ j, (x j)ᴴ *ᵥ v ≠ 0 := by
    by_contra! bad
    have aux (Y : Sq I) (hy : Y ∈ Submodule.span ℂ (Set.range x)) : Yᴴ *ᵥ v = 0 := by
      induction hy using Submodule.span_induction with
      | mem _ he => obtain ⟨j,rfl⟩ := he; exact bad j
      | zero => simp
      | add _ _ _ _ a b => simp [conjTranspose_add,add_mulVec,a,b]
      | smul _ _ _ a => simp [conjTranspose_smul,smul_mulVec,a]
    exact hv (by simpa using aux 1 h)
  have sq (j : O) : star v ⬝ᵥ ((x j * (x j)ᴴ) *ᵥ v) =
      star ((x j)ᴴ *ᵥ v) ⬝ᵥ ((x j)ᴴ *ᵥ v) := by
    rw [← jdGram_pull,conjTranspose_conjTranspose]
  obtain ⟨j,hj⟩ := nz
  simp only [center_mass,Matrix.sum_mulVec,dotProduct_sum,sq]
  exact Finset.sum_pos' (fun _ _ => dotProduct_star_self_nonneg _)
    ⟨j,Finset.mem_univ j,Matrix.dotProduct_star_self_pos_iff.mpr hj⟩

def center_scale (x : O → Sq I) : Sq I := (CFC.sqrt (center_mass x))⁻¹

omit [DecidableEq O] in
theorem center_scale_herm (x : O → Sq I) : (center_scale x)ᴴ = center_scale x :=
  ((CFC.sqrt_nonneg (center_mass x)).posSemidef.1.inv).eq

omit [DecidableEq O] in
theorem center_root_det (h : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x)) :
    IsUnit (CFC.sqrt (center_mass x)).det := by
  have pd := center_pos h
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply isUnit_of_mul_isUnit_left (y := CFC.sqrt (center_mass x))
  rw [CFC.sqrt_mul_sqrt_self _ pd.posSemidef.nonneg]
  exact pd.isUnit

omit [DecidableEq O] in
theorem center_scale_norm (h : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x)) :
    center_scale x * center_mass x * center_scale x = 1 := by
  have eq := CFC.sqrt_mul_sqrt_self (center_mass x) (center_pos h).posSemidef.nonneg
  have unit := center_root_det h
  conv_lhs => arg 1; arg 2; rw [← eq]
  rw [center_scale,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit,Matrix.one_mul,
    Matrix.mul_nonsing_inv _ unit]

omit [DecidableEq O] in
theorem center_scale_comm_of (h : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x))
    (hc : T * center_mass x = center_mass x * T) :
    T * center_scale x = center_scale x * T := by
  have comm : Commute (center_mass x) T := hc.symm
  have root : CFC.sqrt (center_mass x) * T = T * CFC.sqrt (center_mass x) :=
    (comm.cfcₙ_nnreal NNReal.sqrt).eq
  have unit := center_root_det h
  have eq := congrArg (fun Y => center_scale x * Y * center_scale x) root
  dsimp only [center_scale] at eq
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ unit,Matrix.one_mul,
    ← Matrix.mul_assoc _ T,Matrix.mul_assoc _ (CFC.sqrt (center_mass x)) (CFC.sqrt (center_mass x))⁻¹,
    Matrix.mul_nonsing_inv _ unit,Matrix.mul_one] at eq
  exact eq

theorem center_scale_commute (hx : ∀ i j, ((x i)ᴴ * x j).trace = (1:Sq O) i j)
    (h : (1 : Sq I) ∈ Submodule.span ℂ (Set.range x))
    (ht : ∀ j, T * x j ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ j, Tᴴ * x j ∈ Submodule.span ℂ (Set.range x)) :
    T * center_scale x = center_scale x * T :=
  center_scale_comm_of h (center_commute hx ht hs)

end RegularBridge
#print axioms RegularBridge.center_mass
#print axioms RegularBridge.center_expand
#print axioms RegularBridge.center_commute
#print axioms RegularBridge.center_trace
#print axioms RegularBridge.center_pos
#print axioms RegularBridge.center_scale
#print axioms RegularBridge.center_scale_herm
#print axioms RegularBridge.center_root_det
#print axioms RegularBridge.center_scale_norm
#print axioms RegularBridge.center_scale_comm_of
#print axioms RegularBridge.center_scale_commute
