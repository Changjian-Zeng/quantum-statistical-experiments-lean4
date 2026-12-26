import PhaseRatePath
import SupportRateTop

noncomputable section
namespace ArcRates
open Matrix QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G}

theorem mixed_reverse (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (d : Set.Ioo (0:ℝ) 1) :
    LinearMap.range (firstMix ρ σ d.val).mulVecLin ≤ LinearMap.range σ.mulVecLin ↔
      LinearMap.range ρ.mulVecLin ≤ LinearMap.range σ.mulVecLin := by
  constructor
  · intro p
    have k := sub_pos.mpr d.property.2
    have h : ((Real.exp 0 : ℂ) • firstMix ρ σ d.val - (1-d.val) • ρ).PosSemidef := by
      rw [Real.exp_zero,Complex.ofReal_one,one_smul,firstMix,add_sub_cancel_left]
      exact hs.1.smul d.property.1.le
    have a := range_le_of_scaled_bound (hr.1.smul k.le) (firstMix_state hr hs d.property).1 h
    apply le_trans _ (a.trans p)
    rintro _ ⟨x,rfl⟩
    refine ⟨(1-d.val)⁻¹ • x,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,Matrix.smul_mulVec,Matrix.mulVec_smul,
      smul_inv_smul₀ k.ne']
  intro p
  rintro _ ⟨x,rfl⟩
  have l : ρ *ᵥ x ∈ LinearMap.range σ.mulVecLin := p (show ρ *ᵥ x ∈
    LinearMap.range ρ.mulVecLin from ⟨x,rfl⟩)
  rw [mulVecLin_apply,firstMix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    ← Complex.coe_smul,← Complex.coe_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ l)
    (Submodule.smul_mem _ _ (show σ *ᵥ x ∈ LinearMap.range σ.mulVecLin from ⟨x,rfl⟩))

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (ne : X 0 ≠ X 1) (e d : Set.Ioo (0:ℝ) 1)

include hx

include hy ne

theorem mixed_pair_tests :
    PairTests (mixedTarget (X 0) (X 1) e.val) Y ↔
      LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin ∧
      (LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin →
        LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin) := by
  have a := mixed_reverse (hx 0) (hx 1) e
  refine ⟨fun p => ⟨p.2.1 1 0 (mixed_support (hx 0) (hx 1) e.property),
    fun q => p.2.1 0 1 (a.mpr q)⟩,?_⟩
  rintro ⟨b,c⟩
  have g := meet_of_sub hy b
  refine ⟨fun h => (firstMix_distinct ne e.property h).elim,?_,
    fun _ => meet_overlap hy g,fun _ => g⟩
  intro i j h
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact c (a.mp h)
  · exact b
  · exact le_rfl

theorem mixed_pair_both :
    PairTests (mixedTarget (X 0) (X 1) e.val) (mixedTarget (Y 0) (Y 1) d.val) ↔
      (LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin →
        LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin) := by
  rw [mixed_pair_tests hx (mixed_state (hy 0) (hy 1) d.property) ne e]
  exact (and_iff_right (mixed_support (hy 0) (hy 1) d.property)).trans
    (imp_congr_right fun _ => mixed_reverse (hy 0) (hy 1) d)

omit hy in
theorem mixed_pair_positive :
    0 < CatalystCenterPetz.asymptoticRateOf
      (plainBlocks (mixedTarget (X 0) (X 1) e.val) (mixedTarget (X 0) (X 1) d.val)) := by
  apply pos_iff_ne_zero.mpr
  intro h
  exact (rate_zero_iff (mixed_state (hx 0) (hx 1) e.property)
    (mixed_state (hx 0) (hx 1) d.property)).mp h ((mixed_pair_both hx hx ne e d).mpr id)


end ArcRates
#print axioms ArcRates.mixed_reverse
#print axioms ArcRates.mixed_pair_tests
#print axioms ArcRates.mixed_pair_both
#print axioms ArcRates.mixed_pair_positive