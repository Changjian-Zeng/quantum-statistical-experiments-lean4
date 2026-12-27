import AcoFApprox
import AcoFLimit
import AcoFBlock
import AcoRegular

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker


open Filter Topology CatalystCenterPetz
variable {u v : ℝ}

theorem f_upper (hu : 0 < u) (hv : 0 < v) :
    asymptoticRateOf (plainBlocks (src u v) (tgt u v)) ≤ 1 := by
  have h := experiment_faithful hu hv
  rw [rate_eq_blocks (plain_stable (src u v) (tgt u v) (fun i => (h false i).2) (fun i => (h true i).2))]
  apply sSup_le
  rintro _ ⟨_,⟨n,k,hn,hk,rfl⟩,rfl⟩
  have hkn := f_block_bound (X := src u v) (Y := tgt u v)
    (level u v) (level_pos hu hv) rfl rfl (basic_pd false)
    (fun i => (basic_diag false i).trans (basic_diag true i).symm)
    (fun i => (h false i).2) (level_ne u v) hk
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),one_mul]
  exact_mod_cast hkn

theorem f_vertical (hu : 0 < u) (hv : 0 < v) (d : Bool) :
    ContinuousAt (fun w => experiment u w d) v := by
  have h : ContinuousAt (fun w => (u,w)) v := continuousAt_const.prodMk_nhds continuousAt_id
  exact continuousAt_pi.mpr (fun i => (family_cont (z := (u,v)) hu hv d i).comp h)

theorem f_rate (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hw : ∀ w : ℝ, 0 < w → Real.log w / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3) →
      ¬ Irrational (Real.log w / Real.log u) →
      ∃ n : ℕ, 0 < n ∧ plainBlocks (src u w) (tgt u w) n n) :
    asymptoticRateOf (plainBlocks (src u v) (tgt u v)) = 1 := by
  have hu' := zero_lt_one.trans hu
  refine le_antisymm (f_upper hu' hv) ?_
  apply f_continuous_rate (src u) (tgt u) v (experiment_faithful hu' hv false)
    (rows_distinct hu' hv false) (experiment_faithful hu' hv true)
    (f_vertical hu' hv false) (f_vertical hu' hv true)
  exact (f_near hu hv ht).mono fun w h =>
    ⟨fun i => (experiment_faithful hu' h.1 false i).isQuantumState,
      fun i => (experiment_faithful hu' h.1 true i).isQuantumState,hw w h.1 h.2.1 h.2.2⟩

end ArithmeticCriticalObstruction
