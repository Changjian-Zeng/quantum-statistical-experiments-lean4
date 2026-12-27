import QuantumCommon.KrausRange

/-! Invariance of the auxiliary support shared by all rows above a given input. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι I J G : Type} [Fintype I] [Fintype J] [Fintype G]

private theorem support_factor {A B : Matrix I I ℂ}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ D : Matrix I I ℂ, B * D = A := by
  classical
  have hc (j : I) : ∃ v, B *ᵥ v = Aᵀ j := by
    apply h
    refine ⟨Pi.single j 1, ?_⟩
    rw [mulVecLin_apply, mulVec_single_one]
    rfl
  choose u hu using hc
  refine ⟨Matrix.of fun i j => u j i, ?_⟩
  ext i j
  exact congrFun (hu j) i

/-- Fixing an output coordinate gives a vector in the second factor's range. -/
private theorem auxiliary_slice {A : Matrix J J ℂ} {B : Matrix G G ℂ}
    {v : J × G → ℂ} (h : v ∈ LinearMap.range (A ⊗ₖ B).mulVecLin) (t : J) :
    (fun g => v (t,g)) ∈ LinearMap.range B.mulVecLin := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨fun g => ∑ s, A t s * x (s,g), ?_⟩
  funext g
  simp only [mulVecLin_apply, mulVec, dotProduct, Finset.mul_sum,
    Fintype.sum_prod_type, kronecker_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq G]

/-- A common product return sends the intersection over all input super-spaces
into the same auxiliary space, separately for each Kraus operator. -/
theorem invariant_output (X : ι → Matrix I I ℂ) (Y : ι → Matrix J J ℂ)
    (K : ι → Matrix G G ℂ) (hx : ∀ j, IsQuantumState (X j))
    (hk : ∀ j, IsQuantumState (K j)) (Φ : CPTPMap (I × G) (J × G))
    (h : ∀ j, Φ.apply (X j ⊗ₖ K j) = Y j ⊗ₖ K j)
    (i : ι) (P : Matrix I I ℂ) (S : Matrix G G ℂ)
    (hp : LinearMap.range P.mulVecLin = LinearMap.range (X i).mulVecLin)
    (ss : S * S = S)
    (hs : ∀ v, v ∈ LinearMap.range S.mulVecLin ↔
      ∀ j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
        v ∈ LinearMap.range (K j).mulVecLin) :
    ∀ l, ((1 : Matrix J J ℂ) ⊗ₖ S) * Φ.kraus l * (P ⊗ₖ S) =
      Φ.kraus l * (P ⊗ₖ S) := by
  intro l
  apply Matrix.ext_of_mulVec_single
  intro a
  let x := (P ⊗ₖ S) *ᵥ Pi.single a 1
  let y := Φ.kraus l *ᵥ x
  have hslice (t : J) : (fun g => y (t,g)) ∈ LinearMap.range S.mulVecLin := by
    apply (hs _).mpr
    intro j hij
    obtain ⟨D, hd⟩ := support_factor (hp.le.trans hij)
    have hsj : LinearMap.range S.mulVecLin ≤ LinearMap.range (K j).mulVecLin :=
      fun v hv => (hs v).mp hv j hij
    obtain ⟨E, he⟩ := support_factor hsj
    have hin : x ∈ LinearMap.range (X j ⊗ₖ K j).mulVecLin := by
      refine ⟨(D ⊗ₖ E) *ᵥ Pi.single a 1, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, ← mul_kronecker_mul, hd, he]
    have hout : y ∈ LinearMap.range (Y j ⊗ₖ K j).mulVecLin := by
      rw [← h j]
      exact kraus_mem_range Φ ((hx j).1.kronecker (hk j).1) l hin
    exact auxiliary_slice hout t
  have hfix (t : J) : S *ᵥ (fun g => y (t,g)) = fun g => y (t,g) := by
    obtain ⟨z,hz⟩ := hslice t
    rw [← hz, mulVecLin_apply, mulVec_mulVec, ss]
  simp only [← mulVec_mulVec]
  change ((1 : Matrix J J ℂ) ⊗ₖ S) *ᵥ y = y
  funext ⟨t,g⟩
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul] using congrFun (hfix t) g

end QuantumCommon
