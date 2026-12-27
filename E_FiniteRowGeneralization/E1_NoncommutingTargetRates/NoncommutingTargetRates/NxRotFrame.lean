import NxRotBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m g l : ℕ} {T D U Q I J : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {V : T → Sq D}

omit [DecidableEq D] in
theorem rot_meet (ha : ∀ i, (V i)ᴴ = V i) (hp : ∀ i, V i * V i = V i)
    (hx : ∃ x, x ≠ 0 ∧ ∀ i, V i *ᵥ x = x) :
    ∃ P : Sq D, P ≠ 0 ∧ HighPair P V ∧ ∀ x, (∀ i, V i *ᵥ x = x) → P *ᵥ x = x := by
  let R := ⨅ i, LinearMap.range (V i).mulVecLin
  let P := Ortho R
  obtain ⟨hs,he,hr⟩ := ortho_spec R
  have hf (x : D → ℂ) (h : ∀ i, V i *ᵥ x = x) : P *ᵥ x = x := by
    have hm : x ∈ R := (Submodule.mem_iInf _).mpr (fun i => ⟨x,h i⟩)
    rw [← hr] at hm
    obtain ⟨y,rfl⟩ := hm
    rw [mulVecLin_apply,Matrix.mulVec_mulVec,he]
  refine ⟨P,?_,⟨hs,he,ha,hp,?_⟩,hf⟩
  · obtain ⟨x,hx,h⟩ := hx
    intro hz
    exact hx ((hf x h).symm.trans (by rw [hz,Matrix.zero_mulVec]))
  intro i
  exact fix_mul _ (hp i) _ (hr.le.trans (iInf_le _ i))

theorem rot_pair (f : PathFrame D U Q) {P : Sq D} (he : f.vᴴ * P * f.v = FloorP U Q)
    (w : HighPair P V) (hi : ∀ x, (∀ i, V i *ᵥ x = x) → P *ᵥ x = x) :
    let W := fun i => f.vᴴ * V i * f.v
    HighPair (FloorP U Q) W ∧ ∀ x, (∀ i, W i *ᵥ x = x) → FloorP U Q *ᵥ x = x := by
  have hc := fun i => frame_covers f P (V i) he (w.square i) (w.common i)
  refine ⟨⟨floor_p_adj U Q,floor_p_idem U Q,?_,fun i => (hc i).1,fun i => (hc i).2⟩,?_⟩
  · intro i
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,w.rows,
      Matrix.mul_assoc]
  intro x hx
  have h (i : T) : V i *ᵥ f.v *ᵥ x = f.v *ᵥ x := by
    have hh := congrArg (fun y => f.v *ᵥ y) (hx i)
    change f.v *ᵥ (f.vᴴ * V i * f.v) *ᵥ x = _ at hh
    rwa [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
      f.row,Matrix.one_mul,← Matrix.mulVec_mulVec] at hh
  rw [← he,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hi _ h,Matrix.mulVec_mulVec,
    f.col,Matrix.one_mulVec]

theorem rot_frame (ha : ∀ i, (V i)ᴴ = V i) (hp : ∀ i, V i * V i = V i)
    (hx : ∃ x, x ≠ 0 ∧ ∀ i, V i *ᵥ x = x) :
    ∃ (U Q : Type) (_ : Fintype U) (_ : Fintype Q) (_ : DecidableEq U) (_ : DecidableEq Q)
      (f : PathFrame D U Q),
      let W := fun i => f.vᴴ * V i * f.v
      HighPair (FloorP U Q) W ∧ ∀ x, (∀ i, W i *ᵥ x = x) → FloorP U Q *ᵥ x = x := by
  obtain ⟨P,hn,w,hi⟩ := rot_meet ha hp hx
  obtain ⟨U,Q,_,_,_,_,f,he⟩ := frame_exists w.star w.idem hn
  exact ⟨U,Q,_,_,_,_,f,rot_pair f he w hi⟩

end NoncommutingTargetRates
