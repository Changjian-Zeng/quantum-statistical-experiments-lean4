import OrbitConversion

/-! Preparation near a singular state on its fixed support. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder

variable {ι J : Type} [Fintype J] [DecidableEq J]

private theorem support_letter_fix {U A P : Sq J} (hp : P * U = U)
    (ha : LinearMap.range A.mulVecLin ≤ LinearMap.range U.mulVecLin) : P * A = A := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨v,hv⟩ := ha (show A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin from ⟨_,rfl⟩)
  change U *ᵥ v = A *ᵥ Pi.single j 1 at hv
  rw [← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_mulVec, hp]

/-- The nearby matrices need only be Hermitian of trace one and supported
on the central state. Their positivity follows from the preparation. -/
theorem support_letter_neighborhood [Fintype ι] [DecidableEq ι] [Nonempty J]
    {α : Type} {l : Filter α} {Z : α → ι → Sq J} {U : Sq J} (hu : IsQuantumState U)
    (hz : ∀ᶠ x in l, ∀ i, (Z x i).IsHermitian ∧ (Z x i).trace = 1 ∧
      LinearMap.range (Z x i).mulVecLin ≤ LinearMap.range U.mulVecLin)
    (ht : ∀ i, Tendsto (fun x => Z x i) l (𝓝 U)) :
    ∀ᶠ x in l, Exact noisyLetter (Z x) := by
  have hn : U ≠ 0 := by
    intro e
    exact zero_ne_one (by simpa only [e,trace_zero] using hu.2 : (0:ℂ) = 1)
  obtain ⟨G,f,d,n,V,hv,he,hp⟩ := frame_support_single hu.1 hn
  let W := fun x i => Vᴴ * Z x i * V
  have hw : ∀ᶠ x in l, ∀ i, (W x i).IsHermitian ∧ (W x i).trace = 1 := by
    filter_upwards [hz] with x h i
    constructor
    · simp only [W, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
        (h i).1.eq, Matrix.mul_assoc]
    · rw [show W x i = Vᴴ * Z x i * V from rfl, trace_mul_cycle,
        support_letter_fix he (h i).2.2, (h i).2.1]
  have hc : Continuous (fun A : Sq J => Vᴴ * A * V) := by
    apply continuous_matrix
    intro a b
    simp only [Matrix.mul_apply]
    fun_prop
  have ht' (i : ι) : Tendsto (fun x => W x i) l (𝓝 (Vᴴ * U * V)) :=
    (hc.tendsto U).comp (ht i)
  obtain ⟨Φ,hΦ⟩ := mean_push_channel V hv
  filter_upwards [hz,letter_neighborhood hp hw ht'] with x h g
  apply exact_trans g
  refine ⟨Φ,fun i => ?_⟩
  rw [hΦ]
  exact index_support_embed (fun i => (h i).1) (fun i => support_letter_fix he (h i).2.2) i

end QuantumCommon
