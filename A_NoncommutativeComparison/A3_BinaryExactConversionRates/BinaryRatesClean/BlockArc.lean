import ExactSingleRead

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {R : ℝ}

theorem ratio_log {x y : ℝ} {n m : ℕ} (hx : 0 < x) (hy : 0 < y) (hn : 0 < n)
    (h : x ^ n ≤ y ^ m) : (m:ℝ) / n * (-Real.log y) ≤ -Real.log x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm (-Real.log x)]
  exact (log_factor hx hy n m).mp h

theorem block_rows (u : Charts Z) (v : Charts B) [Nonempty u.F] [Nonempty v.F]
    (g : R ∈ blockSlopes (plainBlocks Z B)) : StepRows u v hz hy R := by
  obtain ⟨n,m,hn,f,rfl⟩ := g
  have : Nonempty (blockChart u n).F := inferInstanceAs (Nonempty (Fin n → u.F))
  have : Nonempty (blockChart v m).F := inferInstanceAs (Nonempty (Fin m → v.F))
  intro L _ _ _ a s op
  constructor
  · intro p i _ h
    have q : 0 < pairOrder s (freq i) :=
      inv_pos.mpr (Finset.sum_pos (fun l _ => mul_pos (p l) (h l)) Finset.univ_nonempty)
    have : Nonempty (plusInput (sample u hz a s)).D := ‹Nonempty u.F›
    have : Nonempty (plusInput (sample v hy a s)).D := ‹Nonempty v.F›
    have e := exact_pair_read (fcBlock_state hz n) (fcBlock_state hy m)
      (blockChart u n) (blockChart v m) f a s op.1 i p q
    rw [sample_plus_tensor u hz,sample_plus_tensor v hy,pair_tensor_value _ _ _ _ q,
      pair_tensor_value _ _ _ _ q] at e
    exact ratio_log (pair_trace_pos _ i _ q) (pair_trace_pos _ i _ q) hn e
  · intro b t p i _ _
    have q := single_order_pos t p (freq_nn i)
    have : Nonempty (minusInput b (sample u hz a s)).D := ‹Nonempty u.F›
    have : Nonempty (minusInput b (sample v hy a s)).D := ‹Nonempty v.F›
    have e := exact_single_read (fcBlock_state hz n) (fcBlock_state hy m)
      (blockChart u n) (blockChart v m) f a s op.1 b i t p q
    rw [sample_minus_tensor b u hz,sample_minus_tensor b v hy,single_tensor_value _ _ _ _ q,
      single_tensor_value _ _ _ _ q] at e
    exact ratio_log (single_trace_pos _ i _ q) (single_trace_pos _ i _ q) hn e

theorem block_direct (u : Charts Z) (v : Charts B) (hm : HasMeet B)
    (g : R ∈ blockSlopes (plainBlocks Z B)) :
    Nonempty u.F → DirectRows u v hz hy R := by
  intro _
  have : Nonempty v.F := v.nonempty hm
  exact direct_rows_iff.mpr (block_rows hz hy u v g)

theorem block_phase (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) (hm : HasMeet B)
    (R : ℝ) (g : R ∈ blockSlopes (plainBlocks Z B)) : PhaseBound hz hy R := by
  obtain ⟨u⟩ := charts_exist Z
  obtain ⟨v⟩ := charts_exist B
  exact (direct_guard hm u v).mpr ⟨square_necessary hz hy hnz hny g,block_direct hz hy u v hm g⟩

end ArcOrder
#print axioms ArcOrder.ratio_log
#print axioms ArcOrder.block_rows
#print axioms ArcOrder.block_direct
#print axioms ArcOrder.block_phase
