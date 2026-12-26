import QuantumCommon.ArcTaylorOrbit

/-! The smallest invariant subspace containing a given subspace.
The dimension bound comes from the linearized action of the algebra. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped TensorProduct
variable {I : Type} [Fintype I] [DecidableEq I]

def arcOrbitHull (S : StarSubalgebra ℂ (Sq I)) (P : Submodule ℂ (I → ℂ)) :
    Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ {v | ∃ (M : S) (p : P), M.val *ᵥ p.val = v}

variable {S : StarSubalgebra ℂ (Sq I)} {P : Submodule ℂ (I → ℂ)}

theorem arcOrbitHull_basic {M : Sq I} (hm : M ∈ S) {v : I → ℂ} (hv : v ∈ P) :
    M *ᵥ v ∈ arcOrbitHull S P :=
  Submodule.subset_span ⟨⟨M,hm⟩,⟨v,hv⟩,rfl⟩

theorem arcOrbitHull_le (S : StarSubalgebra ℂ (Sq I)) (P : Submodule ℂ (I → ℂ)) :
    P ≤ arcOrbitHull S P := by
  intro v hv
  simpa using arcOrbitHull_basic S.one_mem hv

theorem arcOrbitHull_mem {M : Sq I} (hm : M ∈ S) {v : I → ℂ} (hv : v ∈ arcOrbitHull S P) :
    M *ᵥ v ∈ arcOrbitHull S P := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨N,p,rfl⟩ := hv
    rw [Matrix.mulVec_mulVec]
    exact arcOrbitHull_basic (S.mul_mem hm N.property) p.property
  | zero => simp
  | add v w _ _ hv hw =>
    rw [Matrix.mulVec_add]
    exact (arcOrbitHull S P).add_mem hv hw
  | smul c v _ hv =>
    rw [Matrix.mulVec_smul]
    exact (arcOrbitHull S P).smul_mem c hv

theorem arcOrbitHull_min {W : Submodule ℂ (I → ℂ)} (hp : P ≤ W)
    (hw : ∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) : arcOrbitHull S P ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,p,rfl⟩
  exact hw M.val M.property p.val (hp p.property)

theorem arcOrbitHull_mono (S : StarSubalgebra ℂ (Sq I)) {Q : Submodule ℂ (I → ℂ)}
    (h : P ≤ Q) : arcOrbitHull S P ≤ arcOrbitHull S Q :=
  arcOrbitHull_min (h.trans (arcOrbitHull_le S Q)) (fun _ hm _ hv => arcOrbitHull_mem hm hv)

private def arcOrbit_action (S : StarSubalgebra ℂ (Sq I)) (P : Submodule ℂ (I → ℂ)) :
    S →ₗ[ℂ] P →ₗ[ℂ] (I → ℂ) where
  toFun M := M.val.mulVecLin.comp P.subtype
  map_add' M N := by
    ext p : 1
    exact Matrix.add_mulVec M.val N.val p.val
  map_smul' c M := by
    ext p : 1
    exact Matrix.smul_mulVec c M.val p.val

theorem arcOrbitHull_finrank (S : StarSubalgebra ℂ (Sq I)) (P : Submodule ℂ (I → ℂ)) :
    Module.finrank ℂ (arcOrbitHull S P) ≤ Module.finrank ℂ S * Module.finrank ℂ P := by
  let _ : FiniteDimensional ℂ S := inferInstanceAs (FiniteDimensional ℂ S.toSubalgebra)
  let L : S ⊗[ℂ] P →ₗ[ℂ] (I → ℂ) := TensorProduct.lift (arcOrbit_action S P)
  have he : arcOrbitHull S P ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,p,rfl⟩
    exact ⟨M ⊗ₜ[ℂ] p,TensorProduct.lift.tmul (f' := arcOrbit_action S P) M p⟩
  refine (Submodule.finrank_mono he).trans ((LinearMap.finrank_range_le L).trans ?_)
  rw [Module.finrank_tensorProduct]

theorem arcOrbitHull_rank {n : ℕ} (A : Sq (Fin n → I)) :
    Module.finrank ℂ (arcOrbitHull (arcOrbit I n) (LinearMap.range A.mulVecLin)) ≤
      (n+1)^(Fintype.card I ^ 2) * A.rank :=
  (arcOrbitHull_finrank _ _).trans (Nat.mul_le_mul_right _ (arcOrbit_finrank I n))

theorem arcOrbitHull_tensor {n : ℕ} (A : Sq I) (P : Submodule ℂ ((Fin n → I) → ℂ))
    {v : (Fin n → I) → ℂ} (hv : v ∈ arcOrbitHull (arcOrbit I n) P) :
    tensorPowerMat A n *ᵥ v ∈ arcOrbitHull (arcOrbit I n) P :=
  arcOrbitHull_mem (arcOrbit_tensor A n) hv

end QuantumCommon
