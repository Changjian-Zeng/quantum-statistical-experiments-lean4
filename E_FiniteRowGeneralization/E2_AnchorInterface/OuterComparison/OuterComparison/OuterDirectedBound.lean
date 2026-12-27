import OuterComparison.OuterDirected
import OuterComparison.OuterGeometry

/-! A projection measurement detects any excess target mass outside
the anchor. The target may have arbitrary off-diagonal blocks. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ}

theorem outer_projection_deviation (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hq : Q.IsHermitian) (eq : Q * Q = Q) :
    ∀ i, |outerMass Q Z i - outerMass Q Y i| ≤
      traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 := by
  have effect : BinaryEffect Q := by
    refine ⟨?_,outer_complement_psd hq eq⟩
    have h := posSemidef_self_mul_conjTranspose Q
    rwa [hq.eq,eq] at h
  have mass (V : τ → Sq J) (i : τ) : outerMass Q V i = (V i * Q).trace.re := by
    rw [outerMass,trace_mul_cycle,eq,trace_mul_comm]
  intro i
  have h := frame_trace_le (hz i).1.1 (hy i).1.1 ((hz i).2.trans (hy i).2.symm) effect
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at h
  rwa [mass,mass]

theorem outer_directed_bound (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, IsQuantumState (Z i)) (hp : OuterProjection (X o) P)
    (hq : Q.IsHermitian) (eq : Q * Q = Q) (he : Q * Z o * Q = 0)
    (hk : ∀ i, IsQuantumState (K i)) (hs : ∀ i, supportedIn (K i) (K o))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i)) :
    ∀ i, max (outerMass Q Y i - outerMass P X i) 0 ≤
      traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 := by
  intro i
  have ht := (outer_directed_comparison hx hz hp hq eq he hk hs h).1 i
  apply le_trans _ (outer_projection_deviation hz hy hq eq i)
  refine max_le ?_ (abs_nonneg _)
  rw [abs_sub_comm]
  exact (sub_le_sub_left ht _).trans (le_abs_self _)

end QuantumCommon
