import QuantumCommon.MeanBlockCompress
import QuantumCommon.MeanFrameSupport
import QuantumCommon.MeanFrameSupportMetric
import QuantumCommon.MeanDualZero

/-! A support-independent test for reversibility of a given conversion.
It includes the zero experiment and empty spaces. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {A : τ → Sq I} {B : τ → Sq J}

theorem mean_cut_exists (ha : ∀ i, (A i).PosSemidef) (hn : (∑ i, A i) ≠ 0) :
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (_n : Nonempty K) (V : Matrix I K ℂ),
      let C := fun i => Vᴴ * A i * V
      Vᴴ * V = 1 ∧ (∀ i, V * Vᴴ * A i = A i) ∧
      (∀ i, (C i).PosSemidef) ∧ (∑ i, C i).PosDef ∧
      Exact A C ∧ Exact C A ∧ meanMoment C = meanMoment A := by
  obtain ⟨K,f,d,n,V,hv,he,hp⟩ := frame_support ha hn
  obtain ⟨h₁,h₂⟩ := mean_isometry_exact V ha hv he
  exact ⟨K,f,d,n,V,hv,he,fun i => (ha i).conjTranspose_mul_mul_same V,
    hp,h₁,h₂,frame_support_moment ha hv he⟩

theorem mean_cut_compare (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (h : Exact A B) (hn : (∑ i, A i) ≠ 0) :
    meanMoment B ≤ meanMoment A ∧ (Exact B A ↔ meanMoment A = meanMoment B) := by
  have hn' := mt (mean_total_zero_iff h ha hb).mpr hn
  obtain ⟨K,f,d,n,V,_,_,hc,hk,hac,hca,hc'⟩ := mean_cut_exists ha hn
  obtain ⟨L,g,e,m,W,_,_,hd,hl,hbd,hdb,hd'⟩ := mean_cut_exists hb hn'
  have hcd := exact_trans hca (exact_trans h hbd)
  rw [← hc',← hd']
  refine ⟨mean_moment_order hc hk hl hcd,?_⟩
  obtain ⟨T,ht⟩ := hcd
  rw [← (mean_moment_iff hc hd hk hl ht).1]
  exact ⟨fun g => exact_trans hdb (exact_trans g hac),
         fun g => exact_trans hbd (exact_trans g hca)⟩

theorem mean_moment_full (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef)
    (h : Exact A B) :
    meanMoment B ≤ meanMoment A ∧
    (Exact B A ↔ meanMoment A = meanMoment B ∧ (Nonempty I ∨ IsEmpty J)) := by
  by_cases hz : (∑ i, A i) = 0
  · rw [mean_zero_reverse h ha hb hz,mean_moment_zero ha hz,
      mean_moment_zero hb ((mean_total_zero_iff h ha hb).mp hz)]
    simp
  · have hn : Nonempty I := by
      by_contra he
      let _ : IsEmpty I := not_nonempty_iff.mp he
      apply hz
      ext i
      exact isEmptyElim i
    rw [or_iff_left_of_imp (fun _ => hn),and_iff_left hn]
    exact mean_cut_compare ha hb h hz

theorem mean_moment_reversible [Nonempty I] (ha : ∀ i, (A i).PosSemidef)
    (hb : ∀ i, (B i).PosSemidef) (h : Exact A B) :
    Exact B A ↔ meanMoment A = meanMoment B := by
  rw [(mean_moment_full ha hb h).2, and_iff_left (Or.inl (inferInstance : Nonempty I))]

end QuantumCommon