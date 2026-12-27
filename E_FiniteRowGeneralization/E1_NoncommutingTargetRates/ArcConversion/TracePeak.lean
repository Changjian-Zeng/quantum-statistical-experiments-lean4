import TraceHull
import PeakClosure

noncomputable section
namespace TraceHull
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms OrderFamily PacketSystems
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {L J : Type} [Fintype L] [Fintype J] {b : L} {D : Packet L → ℝ}

structure Reflected (b : L) where
  c : L → ℝ
  p : ∀ i, 0 ≤ c i
  e : 1 < ∑ i, c i
  h : c b = 1
  s : ArcFamily.Partition c

theorem backward_direction {w : L → ℝ} (r : OrderFamily.Reading w D) (m : Backward D) :
    Direction (fun X : States L => log (D X.val.val)) := by
  constructor
  · intro X Y
    change log (D (X.val.val.prod Y.val.val)) = _
    rw [r.mul,log_mul (r.pos _ X.val.property).ne' (r.pos _ Y.val.property).ne']
  · intro X n
    change log (D (X.val.val.tensor n)) = _
    rw [r.tensor (.inr m),log_pow]
  intro X
  have e := m X.val.val (Packet.one L) ((reaches_state (atom L) X.val).mp (mass_floor X))
  rw [r.unit] at e
  exact log_nonneg e

variable [DecidableEq L] {w : L → ℝ}

def Reflected.read (a : Reflected b) (X : States L) : ℝ := log (elevated b a.s X.val.val)

theorem Reflected.direction (a : Reflected b) : Direction a.read := by
  have h := elevated_upper b a.s (one_pos.trans a.e) a.h
  exact backward_direction h.toReading h.mono

theorem reflected_compare (r : Peak w D) (hb : w b = 1) (hs : ∑ i, w i = 0)
    {X Y : States L} (h : ∀ a : Reflected b, a.read Y ≤ a.read X) :
    log (D Y.val.val) ≤ log (D X.val.val) := by
  let : Nonempty X.val.val.D := X.val.property
  let : Nonempty Y.val.val.D := Y.val.property
  apply log_le_log (r.pos _ Y.val.property)
  apply peak_equal (b := b) _ r hb hs
  intro c p e q s
  rw [one_mul]
  exact h ⟨c,p,e,q,s⟩

def reflectedImages (b : L) (W : J → States L) : Set (J → ℝ) :=
  Set.range (fun a : Reflected b => fun i => a.read (W i))

theorem peak_sign (r : Peak w D) (hb : w b = 1) (hs : ∑ i, w i = 0) (W : J → States L) :
    BlockSign (reflectedImages b W) (fun i => log (D (W i).val.val)) := by
  intro a c h
  obtain ⟨X,hX⟩ := combine W a
  obtain ⟨Y,hY⟩ := combine W c
  have v : ∀ p : Reflected b, p.read Y ≤ p.read X := by
    intro p
    rw [hY _ p.direction,hX _ p.direction]
    exact h _ ⟨p,rfl⟩
  have z := reflected_compare r hb hs v
  have u := backward_direction r.toReading r.mono
  exact (hY _ u).symm.trans_le (z.trans_eq (hX _ u))

theorem peak_simultaneous (r : Peak w D) (hb : w b = 1) (hs : ∑ i, w i = 0) (W : J → States L) :
    (fun i => log (D (W i).val.val)) ∈ closure (sums (reflectedImages b W)) := by
  refine joint_closure ?_ (fun i => (backward_direction r.toReading r.mono).nonneg (W i))
    (peak_sign r hb hs W)
  rintro _ ⟨p,rfl⟩ i
  exact p.direction.nonneg (W i)

theorem peak_approximation (r : Peak w D) (hb : w b = 1) (hs : ∑ i, w i = 0)
    (W : J → States L) {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Reflected b) (c : I → ℝ), (∀ i, 0 ≤ c i) ∧
      ∀ j, |log (D (W j).val.val) - ∑ i, c i * (p i).read (W j)| < ε := by
  obtain ⟨v,⟨I,iI,A,c,h,hc,e⟩,q⟩ :=
    Metric.mem_closure_iff.mp (peak_simultaneous r hb hs W) ε he
  choose p hp using fun i => (show ∃ a : Reflected b, (fun j => a.read (W j)) = A i from h i)
  refine ⟨I,iI,p,c,hc,fun j => ?_⟩
  have g := (dist_pi_lt_iff he).mp q j
  simpa only [Real.dist_eq,e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hp] using g

end TraceHull
