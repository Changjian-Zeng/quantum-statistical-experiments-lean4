import QuantumCommon.FcPowFiniteSharp

/-! Nonorthogonal pure targets need not admit any common positive retention.
The infimum of an empty feasible set cannot witness exact conversion. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

theorem fcAt_empty_of_positive (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (h : FcFits X Y p) : ∃ t, FcAt X Y ∅ t := by
  obtain ⟨T,ht⟩ := h
  exact (fcAt_finite_iff hx hy).mpr ⟨T,by simp,fun i =>
    domain_range (T.apply_posSemidef (hx i).1) (hy i).1
      (domain_of_scaled (hp i) (ht i))⟩

def fcSameInput : Fin 2 → Sq Unit := fun _ => letterState ()

def fcRayOutput : Fin 2 → Sq (Fin 2) := ![letterState 0,binFlagPlus]

theorem fcSameInput_state (i : Fin 2) : IsQuantumState (fcSameInput i) :=
  letter_state ()

theorem fcRayOutput_state (i : Fin 2) : IsQuantumState (fcRayOutput i) := by
  fin_cases i
  · exact letter_state _
  · exact binFlagPlus_state

theorem fcRayOutput_product : fcRayOutput 0 * fcRayOutput 1 ≠ 0 := by
  intro h
  have h' := congrArg (fun A => A 0 0) h
  norm_num [fcRayOutput,letterState,Matrix.mul_apply,Fin.sum_univ_two,
    binFlagPlus_entries] at h'

theorem fcRayOutput_disjoint : ¬ SharedRange (fcRayOutput 0) (fcRayOutput 1) := by
  rintro ⟨v,hv,⟨x,hx⟩,⟨y,hy⟩⟩
  change letterState (0 : Fin 2) *ᵥ x = v at hx
  change binFlagPlus *ᵥ y = v at hy
  have hz : v 1 = 0 := by rw [← hx]; simp [letterState,mulVec_diagonal]
  have he : v 0 = v 1 := by rw [← hy]; simp [mulVec,dotProduct,binFlagPlus_entries]
  apply hv
  funext i
  fin_cases i
  · exact he.trans hz
  · exact hz

theorem fcSameInput_shared : SharedRange (fcSameInput 0) (fcSameInput 1) := by
  apply (positive_common_iff (fcSameInput_state 0).1 (fcSameInput_state 1).1).mp
  have hh : (fcSameInput 0 - fcSameInput 0).PosSemidef := by
    rw [sub_self]
    exact PosSemidef.zero
  exact ⟨1,zero_lt_one,_,(fcSameInput_state 0).1,hh,hh,by rw [(fcSameInput_state 0).2,Complex.one_re]⟩

theorem fcRayOutput_no_finite (J : Finset (Fin 2)) (t : ℝ) :
    ¬ FcAt fcSameInput fcRayOutput J t :=
  fun h => fcRayOutput_disjoint
    (fcAt_shared_target fcSameInput_state fcRayOutput_state fcSameInput_shared h)

theorem fcRayOutput_separate :
    (∀ i, ∃ T : CPTPMap Unit (Fin 2), T.apply (fcSameInput i) = fcRayOutput i) ∧
    ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) → ¬ FcFits fcSameInput fcRayOutput p := by
  constructor
  · intro i
    obtain ⟨T,ht⟩ := constant_state_channel Unit _ (fcRayOutput_state i)
    exact ⟨T,by rw [ht,(fcSameInput_state i).2,one_smul]⟩
  · intro p hp h
    obtain ⟨t,ht⟩ := fcAt_empty_of_positive fcSameInput_state fcRayOutput_state hp h
    exact fcRayOutput_no_finite ∅ t ht

theorem fcRayOutput_inf (J : Finset (Fin 2)) :
    fcCost fcSameInput fcRayOutput J = 0 ∧ ¬ Exact fcSameInput fcRayOutput := by
  constructor
  · simp [fcCost,fcRayOutput_no_finite]
  · exact fun h => fcRayOutput_no_finite J 0
      ((fcZero fcSameInput_state fcRayOutput_state).mpr h)

end QuantumCommon
