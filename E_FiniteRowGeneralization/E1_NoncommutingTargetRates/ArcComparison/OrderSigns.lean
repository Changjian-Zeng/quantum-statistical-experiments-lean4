import OrderTests

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid JointLift CongruentForms RegularBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {f : Packet L → ℝ} {c : L → ℝ}

structure MaxBound (c : L → ℝ) (f : Packet L → ℝ) : Prop extends Reading c f where
  below : ∀ X Y, f X ≤ f (X.sum Y)
  above : ∀ X Y, f (X.sum Y) ≤ f X + f Y
  mono : Backward f

theorem Upper.bound (r : Upper c f) : MaxBound c f := by
  refine ⟨r.toReading,fun X Y => ?_,fun X Y => (r.add X Y).le,r.mono⟩
  rw [r.add]
  exact le_add_of_nonneg_right (r.nn Y)

theorem Peak.bound (r : Peak c f) : MaxBound c f := by
  refine ⟨r.toReading,fun X Y => ?_,fun X Y => ?_,r.mono⟩
  · rw [r.join]
    exact le_max_left _ _
  rw [r.join]
  exact max_le (le_add_of_nonneg_right (r.nn Y)) (le_add_of_nonneg_left (r.nn X))

variable [DecidableEq L] {X Y : L → Sq D} {b : L}

def anchorFactor (b : L) (t : ℝ) (i : L) := if i = b then t else 1

omit [Fintype L] in
theorem anchorFactor_pos (b : L) {t : ℝ} (ht : 0 < t) (i : L) : 0 < anchorFactor b t i := by
  unfold anchorFactor
  split <;> simp [ht]

theorem MaxBound.anchor (r : MaxBound c f) (b : L)
    (hx : ∀ i, (X i).PosDef) {t : ℝ} (ht : 0 < t) :
    f (packetOf (fun i => anchorFactor b t i • X i)
      (fun i => (hx i).smul (anchorFactor_pos b ht i))) =
        t ^ (c b) * f (packetOf X hx) := by
  rw [r.scale (.inr r.mono) hx _ (anchorFactor_pos b ht),Finset.sum_eq_single b]
  · simp only [anchorFactor,ite_true,rpow_def_of_pos ht]
  · intro i _ hi
    simp [anchorFactor,hi]
  simp

theorem MaxBound.strict_background (r : MaxBound c f) (hb : 0 < c b)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (e : X b = Y b) (p : ∀ i, i ≠ b → (Y i - X i).PosDef) :
    f (packetOf Y hy) ≤ f (packetOf X hx) := by
  let Z := fun i => if i = b then X b else Y i - X i
  have hz : ∀ i, (Z i).PosDef := by
    intro i
    unfold Z
    split
    · exact hx b
    next h => exact p i h
  have q : Tendsto (fun t : ℝ => t ^ (c b)) (𝓝[>] 0) (𝓝 0) := by
    have a : Continuous (fun t : ℝ => t ^ (c b)) :=
      continuous_id.rpow_const (fun _ => Or.inr hb.le)
    simpa only [zero_rpow hb.ne'] using
      (a.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have a := (tendsto_const_nhds (x := f (packetOf X hx))).add (q.mul_const (f (packetOf Z hz)))
  rw [zero_mul,add_zero] at a
  apply ge_of_tendsto a
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := add_pos one_pos ht
  have u := fold_step hx (fun i => (hz i).smul (anchorFactor_pos b ht i))
    (fun i => (hy i).smul (anchorFactor_pos b hp i)) (fun i => by
      by_cases hi : i = b
      · subst i
        simp [Z,anchorFactor,e,add_smul]
      simp [Z,anchorFactor,hi])
  have g := (r.mono _ _ u).trans (r.above _ _)
  rw [r.anchor b hy hp,r.anchor b hz ht] at g
  exact le_trans (le_mul_of_one_le_left (r.nn _) (Real.one_le_rpow (by linarith) hb.le)) g

theorem approach_one (p : ℝ) : Tendsto (fun t : ℝ => (1+t) ^ p) (𝓝[>] 0) (𝓝 1) := by
  have s : Tendsto (fun t : ℝ => 1+t) (𝓝[>] 0) (𝓝 1) := by
    have a : Tendsto (fun t : ℝ => 1+t) (𝓝 0) (𝓝 (1+0)) :=
      (tendsto_const_nhds (x := (1:ℝ))).add tendsto_id
    simpa using a.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa only [one_rpow] using s.rpow_const (p := p) (Or.inl one_ne_zero)

theorem MaxBound.background (r : MaxBound c f) (hb : 0 < c b)
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (e : X b = Y b) (p : ∀ i, i ≠ b → X i ≤ Y i) :
    f (packetOf Y hy) ≤ f (packetOf X hx) := by
  have a := (approach_one (∑ i, c i)).mul_const (f (packetOf Y hy))
  have d := (approach_one (c b)).mul_const (f (packetOf X hx))
  rw [one_mul] at a d
  apply le_of_tendsto_of_tendsto a d
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := add_pos one_pos ht
  rw [← r.uniform (.inr r.mono) hy hp,← r.anchor b hx hp]
  apply r.strict_background hb
  · simp [anchorFactor,e]
  intro i hi
  simp only [anchorFactor,ite_eq_right hi,one_smul]
  exact thick_difference (hy i) (p i hi) ht

end OrderFamily
