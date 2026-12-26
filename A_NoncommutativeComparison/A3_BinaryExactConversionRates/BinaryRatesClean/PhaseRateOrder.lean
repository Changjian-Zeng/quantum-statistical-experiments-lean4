import PhaseRateLimit

noncomputable section
namespace ArcRates
open ArcForms SlopeForms JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

theorem phase_halfline (nec : PhaseNecessary hz hy) {r a b : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ upperBounds (blockSlopes (plainBlocks Z B)), r ≤ x)
    (t : ∀ x ∈ phaseRates hz hy, x * a ≤ b) : r * a ≤ b := by
  rcases lt_or_ge 0 a with p | p
  · apply (le_div_iff₀ p).mp
    apply h
    exact fun x hx => (le_div_iff₀ p).mpr (t x (phase_contains hz hy nec hx))
  have z := t 0 (phase_zero hz hy nec)
  rw [zero_mul] at z
  exact (mul_nonpos_of_nonneg_of_nonpos hr p).trans z

theorem phase_of_bounds (nec : PhaseNecessary hz hy) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ upperBounds (blockSlopes (plainBlocks Z B)), r ≤ x) :
    PhaseBound hz hy r := by
  obtain ⟨u⟩ := charts_exist Z
  obtain ⟨v⟩ := charts_exist B
  refine (phase_bound_iff u v).mpr ⟨?_,?_⟩
  · intro a b ha hb
    exact phase_halfline hz hy nec hr h fun _ t => t.2.1 a b ha hb
  intro ne
  have keep {K : Type} {F : ∀ W : Packet K, Sq W.D} {q : ℝ} {X Y : Packet K}
      (g : ∀ x, PhaseTests u v hz hy x → AtSlope x F q X Y) : AtSlope r F q X Y := by
    unfold AtSlope
    exact phase_halfline hz hy nec hr h fun x t => g x (((phase_bound_iff u v).mp t.2).2 ne)
  intro K f d n a s p
  constructor
  · intro pos i b
    exact keep fun _ t => (t K a s p).1 pos i b
  · intro l neg pos i b
    exact keep fun _ t => (t K a s p).2 l neg pos i b

theorem phase_of_strict (nec : PhaseNecessary hz hy) {r : ℝ} (hr : 0 ≤ r)
    (p : ∀ s : ℝ, 0 ≤ s → s < r → EventuallyFloor (plainBlocks Z B) s) :
    PhaseBound hz hy r := by
  refine phase_of_bounds hz hy nec hr fun a ha => le_of_not_gt fun lt => ?_
  have stable := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  have nn : 0 ≤ a := ha ⟨1,0,one_pos,stable.empty 1,by simp⟩
  obtain ⟨s,lo,hi⟩ := exists_between lt
  exact lo.not_ge (eventual_le_block_bound ha (p s (nn.trans lo.le) hi))

variable [Nonempty G]
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)

include hz hy hnz hny h₀ h₁ hm

theorem phase_upper (nec : PhaseNecessary hz hy) :
    upperBounds (phaseRates hz hy) = upperBounds (blockSlopes (plainBlocks Z B)) := by
  ext a
  constructor
  · exact fun ha _ t => ha (phase_contains hz hy nec t)
  intro ha x hx
  by_contra! lt
  have stable := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  have nn : 0 ≤ a := ha ⟨1,0,one_pos,stable.empty 1,by simp⟩
  obtain ⟨s,lo,hi⟩ := exists_between lt
  exact lo.not_ge (eventual_le_block_bound ha
    (rate_from_phase hz hy hnz hny h₀ h₁ hm hx.2 (nn.trans lo.le) hi))

theorem phase_all_iff (nec : PhaseNecessary hz hy) :
    ¬ BddAbove (phaseRates hz hy) ↔
      ∀ r : ℝ, 0 ≤ r → EventuallyFloor (plainBlocks Z B) r := by
  refine ⟨phase_unbounded hz hy hnz hny h₀ h₁ hm,?_⟩
  rintro p ⟨a,ha⟩
  have nn : 0 ≤ a := ha (phase_zero hz hy nec)
  rw [phase_upper hz hy hnz hny h₀ h₁ hm nec] at ha
  exact (lt_add_one a).not_ge (eventual_le_block_bound ha (p _ (add_nonneg nn zero_le_one)))

theorem phase_strict_iff (nec : PhaseNecessary hz hy) {r : ℝ} (hr : 0 ≤ r) :
    PhaseBound hz hy r ↔
      ∀ s : ℝ, 0 ≤ s → s < r → EventuallyFloor (plainBlocks Z B) s :=
  ⟨fun p _ => rate_from_phase hz hy hnz hny h₀ h₁ hm p, phase_of_strict hz hy nec hr⟩

end ArcRates
#print axioms ArcRates.phase_halfline
#print axioms ArcRates.phase_of_bounds
#print axioms ArcRates.phase_of_strict
#print axioms ArcRates.phase_upper
#print axioms ArcRates.phase_all_iff
#print axioms ArcRates.phase_strict_iff