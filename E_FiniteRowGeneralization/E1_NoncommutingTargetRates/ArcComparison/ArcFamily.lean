import ArcSpectrum

/-! Low order classification on arbitrary finite or infinite families of positive definite packets. -/
noncomputable section
namespace ArcFamily
open JointGrid CongruentForms PeakForms ExteriorPowers CircleRead SingleSign Set Real
set_option maxHeartbeats 1800000

theorem in_joint_closure {J : Type*} {B : J → Type*} [∀ j, TopologicalSpace (B j)]
    {S : Type*} (F : S → ∀ j, B j) (x : ∀ j, B j)
    (h : ∀ (n : ℕ) (f : Fin n → J),
      (fun i => x (f i)) ∈ closure (range (fun s i => F s (f i)))) :
    x ∈ closure (range F) := by
  classical
  rw [_root_.mem_closure_iff]
  intro U hu hx
  obtain ⟨I, u, ho, sub⟩ := isOpen_pi_iff.mp hu x hx
  let e := Fintype.equivFin I
  let f := fun k => (e.symm k).val
  let V := univ.pi (fun k => u (f k))
  have hv : IsOpen V := by
    rw [isOpen_pi_iff']
    exact fun y hy => ⟨_, fun k => ⟨(ho _ (e.symm k).property).1, hy k (mem_univ _)⟩,
      Subset.rfl⟩
  have hvx : (fun k => x (f k)) ∈ V := fun k _ => (ho _ (e.symm k).property).2
  obtain ⟨_, hw, s, rfl⟩ := _root_.mem_closure_iff.mp (h _ f) V hv hvx
  refine ⟨F s, sub ?_, s, rfl⟩
  intro j hj
  have v (i : I) : F s i.val ∈ u i.val := by
    have r (k) : F s (e.symm k).val ∈ u (e.symm k).val := hw k (mem_univ _)
    exact (show e.symm (e i) = i from e.symm_apply_apply i) ▸ r (e i)
  exact v ⟨j, hj⟩

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}

theorem Physical.roots (h : Physical c g) (X : Packet L) [Nonempty X.D] :
    ∃! x : Column X, Roots g X x := by
  obtain ⟨x, hx, _⟩ := root_prefix h.ordinary h.total X
  exact ⟨x, hx, fun _ hy => hy.unique hx⟩

def readout (s : Partition c) (X : Packet L) : Column X :=
  (eigen_exists (operator_compatible s) X).choose

theorem readout_spec (s : Partition c) (X : Packet L) :
    EigenColumn (operator_compatible s) X (readout s X) :=
  (eigen_exists (operator_compatible s) X).choose_spec

theorem readout_roots (s : Partition c) (X : Packet L) :
    Roots (value s) X (readout s X) := (readout_spec s X).roots

variable {J : Type*}

def physicalImage (c : L → ℝ) (W : J → Packet L) : Set (Columns W) :=
  {x | ∃ g, Physical c g ∧ ∀ j, Roots g (W j) (x j)}

def arcImage (c : L → ℝ) (W : J → Packet L) : Set (Columns W) :=
  {x | ∃ (t : ℝ) (a b : PhaseLabel (Option L)), 0 < t ∧ t ≤ 1 ∧ Steps a ∧ Steps b ∧
    (∀ l, freq a (some l) + freq b (some l) = 2 * t * c l) ∧
    freq a none + freq b none = 2 * (1 - t) ∧ ∀ j, ArcColumn a b t (W j) (x j)}

theorem arc_image_range (total : ∑ l, c l = 1) (W : J → Packet L) :
    arcImage c W = range (fun (s : Partition c) j => readout s (W j)) := by
  ext y
  constructor
  · rintro ⟨t, a, b, ht, hu, ha, hb, hm, hz, hy⟩
    let s := partitionOf total ht hu ha hb hm hz
    exact ⟨s, funext fun j => (readout_roots s (W j)).unique
      ((arc_column_iff s (W j) (y j)).mp (hy j)).roots⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨m, z⟩ := marginal_data s total
    exact ⟨s.index.θ, leftLabel s.label, rightLabel s.label, s.index.ht, s.index.hu,
      left_steps s.finite, right_steps s.finite, m, z,
      fun j => (arc_column_iff s _ _).mpr (readout_spec s (W j))⟩

theorem physical_image_closed (nn : ∀ l, 0 ≤ c l) (total : ∑ l, c l = 1) (W : J → Packet L) :
    IsClosed (physicalImage c W) := by
  have eq : physicalImage c W = ordinaryImage c W := by
    ext x
    constructor
    · rintro ⟨g, h, hx⟩
      exact ⟨g, h.ordinary, hx⟩
    · rintro ⟨g, h, hx⟩
      exact ⟨g, ordinary_physical h total, hx⟩
  rw [eq]
  exact image_closed W nn total

theorem physical_in_closure (h : Physical c g) (W : J → Packet L)
    (nw : ∀ j, Nonempty (W j).D) (x : Columns W) (hx : ∀ j, Roots g (W j) (x j)) :
    x ∈ closure (arcImage c W) := by
  let R : Partition c → Columns W := fun s j => readout s (W j)
  let A : Columns W → Columns W := fun z j i => log (z j i)
  let B : Columns W → Columns W := fun z j i => exp (z j i)
  have cb : Continuous B := continuous_pi fun j => continuous_pi fun i =>
    (continuous_exp.comp ((continuous_apply i).comp (continuous_apply j)))
  have cancel (z : Columns W) (p : ∀ j i, 0 < z j i) : B (A z) = z :=
    funext fun j => funext fun k => exp_log (p j k)
  have cl : A x ∈ closure (range (fun s => A (R s))) := by
    apply in_joint_closure
    intro n f
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨s, y, hy, near⟩ := finite_columns h.ordinary h.total (operator_compatible (c := c))
      (finite_phase_peak h.ordinary) (fun i => W (f i)) (fun i => x (f i))
      (fun i => hx (f i)) (fun i => nw (f i)) he
    refine ⟨_, ⟨s, rfl⟩, (dist_pi_lt_iff he).mpr fun i => (dist_pi_lt_iff he).mpr fun k => ?_⟩
    have eq : y i = readout s (W (f i)) := (hy i).roots.unique (readout_roots s _)
    have b := near i k
    rw [eq] at b
    rw [Real.dist_eq]
    exact b
  rw [arc_image_range h.total]
  have sub : range (fun s => A (R s)) ⊆ B ⁻¹' closure (range R) := by
    rintro _ ⟨s, rfl⟩
    rw [mem_preimage, cancel _ (fun j => (readout_spec s (W j)).pos)]
    exact subset_closure ⟨s, rfl⟩
  have hcl := closure_minimal sub (isClosed_closure.preimage cb) cl
  rw [mem_preimage, cancel _ (fun j => (hx j).pos)] at hcl
  exact hcl

/-- The two partitions, the exponent and the row labels are shared across the whole family.
    Only the sum of the two marginal frequencies is prescribed. -/
theorem classification (nn : ∀ l, 0 ≤ c l) (total : ∑ l, c l = 1)
    (W : J → Packet L) (nw : ∀ j, Nonempty (W j).D) :
    physicalImage c W = closure (arcImage c W) := by
  apply Subset.antisymm
  · rintro x ⟨g, h, hx⟩
    exact physical_in_closure h W nw x hx
  · apply closure_minimal _ (physical_image_closed nn total W)
    rw [arc_image_range total]
    rintro _ ⟨s, rfl⟩
    exact ⟨value s, value_physical s nn total, fun j => readout_roots s (W j)⟩

end ArcFamily
