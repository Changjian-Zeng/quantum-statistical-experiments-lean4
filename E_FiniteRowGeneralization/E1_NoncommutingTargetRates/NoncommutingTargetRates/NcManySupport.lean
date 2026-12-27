import NcManySupportLift
import NcManySupportPower

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m : ℕ} {U Q D I O : Type}
variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

variable {V : Sq (U ⊕ Q)} (Φ : CPMap (Space m (U ⊕ Q) I) (Space m (U ⊕ Q) O))
    (hs : ManySupport m U Q I O * choiOnPairs Φ.toLinearMap = choiOnPairs Φ.toLinearMap)
    (hv : V*V = V) (hu : V * FloorP U Q = FloorP U Q)

include hs hv hu in
theorem many_kraus_support (r : Fin Φ.krausLen) :
    ManySpace m O V * Φ.kraus r * ManySpace m I V = Φ.kraus r * ManySpace m I V :=
  many_vec_consequence (many_kraus_vec Φ hs r) (many_space_support hv hu)

include hs hv hu in
theorem many_kraus_range (r : Fin Φ.krausLen) {x : Space m (U ⊕ Q) I → ℂ}
    (hx : x ∈ LinearMap.range (ManySpace m I V).mulVecLin) :
    Φ.kraus r *ᵥ x ∈ LinearMap.range (ManySpace m O V).mulVecLin := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨Φ.kraus r *ᵥ (ManySpace m I V *ᵥ y),?_⟩
  rw [mulVecLin_apply,mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    many_kraus_support Φ hs hv hu,Matrix.mulVec_mulVec]

include hs hv hu in
theorem many_cp_support {Z : Sq (Space m (U ⊕ Q) I)}
    (hz : ManySpace m I V * Z = Z) : ManySpace m O V * Φ.apply Z = Φ.apply Z := by
  have hh (r : Fin Φ.krausLen) : ManySpace m O V * (Φ.kraus r * Z) = Φ.kraus r * Z := by
    rw [← hz,← Matrix.mul_assoc (Φ.kraus r),← Matrix.mul_assoc,← Matrix.mul_assoc,
      many_kraus_support Φ hs hv hu]
  rw [CPMap.apply,Matrix.mul_sum]
  exact sum_congr rfl fun r _ => by rw [← Matrix.mul_assoc,hh]

include hs hv hu in
theorem many_cp_range {Z : Sq (Space m (U ⊕ Q) I)}
    (hz : LinearMap.range Z.mulVecLin ≤ LinearMap.range (ManySpace m I V).mulVecLin) :
    LinearMap.range (Φ.apply Z).mulVecLin ≤ LinearMap.range (ManySpace m O V).mulVecLin := by
  have he : ManySpace m I V * Z = Z := by
    apply Matrix.mulVec_injective
    funext x
    have hx : Z *ᵥ x ∈ LinearMap.range (ManySpace m I V).mulVecLin := hz ⟨x,rfl⟩
    rw [← Matrix.mulVec_mulVec]
    exact (floor_range_fixed (by rw [many_space_mul,hv]) _).mp hx
  rintro _ ⟨x,rfl⟩
  refine ⟨Φ.apply Z *ᵥ x,?_⟩
  rw [mulVecLin_apply,Matrix.mulVec_mulVec,many_cp_support Φ hs hv hu he]
  rfl

theorem many_fixed_of_range [Fintype D] {A B : Sq D} (ha : A*A = A)
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) : A * B = B := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec]
  exact (floor_range_fixed ha _).mp (h ⟨x,rfl⟩)

include hv in
theorem many_cp_contains
    (hk : LinearMap.range (choiOnPairs Φ.toLinearMap).mulVecLin ≤
      LinearMap.range (ManySupport m U Q I O).mulVecLin)
    (hc : LinearMap.range (FloorP U Q).mulVecLin ≤ LinearMap.range V.mulVecLin)
    {Z : Sq (Space m (U ⊕ Q) I)}
    (hz : LinearMap.range Z.mulVecLin ≤ LinearMap.range (ManySpace m I V).mulVecLin) :
    LinearMap.range (Φ.apply Z).mulVecLin ≤ LinearMap.range (ManySpace m O V).mulVecLin :=
  many_cp_range Φ (many_fixed_of_range many_idem hk) hv (many_fixed_of_range hv hc) hz

theorem many_unit_support
    (T : Sq (Space m (U ⊕ Q) I) →ₗ[ℂ] Sq (Space m (U ⊕ Q) Unit))
    (h : FloorSupport m U Q I * FloorChoi (SuperMat m (U ⊕ Q) I Unit T) =
      FloorChoi (SuperMat m (U ⊕ Q) I Unit T)) :
    ManySupport m U Q I Unit * choiOnPairs T = choiOnPairs T := by
  let e := floorPair m (U ⊕ Q) I
  rw [floor_shuffle,← many_unit_pair] at h
  rw [submatrix_mul_equiv] at h
  exact submatrix_injective e.surjective e.surjective h

end NoncommutingTargetRates
