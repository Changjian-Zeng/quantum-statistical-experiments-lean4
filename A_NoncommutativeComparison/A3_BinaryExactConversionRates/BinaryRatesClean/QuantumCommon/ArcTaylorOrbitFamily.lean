import QuantumCommon.ArcTaylorOrbitSplit
import QuantumCommon.ArcTaylorOrbitCompress
import QuantumCommon.ArcTaylorOrbitCard

/-! A finite resolution by nonzero projections commuting with the algebra,
with a spectral bound for each compressed matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {J : Type} [Fintype J] [DecidableEq J]

theorem arcOrbitProj_complement (W : Submodule ℂ (J → ℂ)) :
    (1 - arcOrbitProj W).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - arcOrbitProj W)
  rwa [conjTranspose_sub,conjTranspose_one,(arcOrbitProj_hermitian W).eq,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,arcOrbitProj_idem,
    sub_self,sub_zero] at h

theorem arcOrbitFamily {D : Sq J} {R : StarSubalgebra ℂ (Sq J)}
    (hd : D.PosSemidef) (hm : D ∈ R) :
    ∃ (E : Type) (_ : Fintype E) (Q : E → Sq J),
      Fintype.card E ≤ finrank ℂ R ∧ (∑ i, Q i) = 1 ∧
      ∀ i, (Q i).IsHermitian ∧ Q i * Q i = Q i ∧ (Q i).PosSemidef ∧
        (1 - Q i).PosSemidef ∧ (∀ A ∈ R, Commute (Q i) A) ∧ 0 < (Q i).trace.re ∧
        ∃ t : ℝ, 0 ≤ t ∧ t * (Q i).trace.re ≤ (finrank ℂ R : ℝ) * D.trace.re ∧
          (Q i * ((t:ℂ) • 1 - D) * Q i).PosSemidef := by
  classical
  let P := fun t => arcOrbitProj (arcOrbitLayer R hd t)
  let k := Finset.univ.image hd.1.eigenvalues
  let s := k.filter fun t => P t ≠ 0
  refine ⟨s,inferInstance,fun i => P i.val,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans (arcOrbit_card hd.1 hm)
  · rw [Finset.sum_coe_sort s P]
    refine (Finset.sum_subset (show s ⊆ k from Finset.filter_subset _ _) ?_).trans
      (arcOrbitLayer_sum R hd)
    intro t ht hn
    exact by_contra fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
  intro i
  obtain ⟨hi,hne⟩ := Finset.mem_filter.mp i.property
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp hi
  have ht : 0 ≤ i.val := he ▸ hd.eigenvalues_nonneg a
  have hp : (P i.val).PosSemidef := arcOrbitProj_pos _
  refine ⟨arcOrbitProj_hermitian _,arcOrbitProj_idem _,hp,arcOrbitProj_complement _,
    fun _ h => arcOrbitLayer_commute h hd _,domain_trace_pos hp hne,i.val,ht,?_,?_⟩
  · dsimp only [P]
    rw [arcOrbitProj_trace,Complex.natCast_re]
    exact arcOrbitLayer_trace R hd ht
  · have h := arcOrbitLayer_compress_range (hd := hd) (S := R) (t := i.val)
      (X := P i.val) (arcOrbitProj_range _).le
    rwa [(arcOrbitProj_hermitian _).eq] at h

end QuantumCommon
