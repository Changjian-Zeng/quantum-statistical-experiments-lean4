import OuterComparison.OuterReduction

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

def outerBounds (X : τ → Sq I) (Y : τ → Sq J) (hy : ∀ i, IsQuantumState (Y i))
    (o : τ) : Set ℝ :=
  {r | ∃ (Z : τ → Sq J) (hz : ∀ i, IsQuantumState (Z i)), Z o = Y o ∧ OuterReturn X Z ∧
    ∀ i, traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 ≤ r}

theorem outer_distance_bounds {A B : Sq J} (ha : IsQuantumState A) (hb : IsQuantumState B) :
    0 ≤ traceDist A B ha.1.1 hb.1.1 ∧ traceDist A B ha.1.1 hb.1.1 ≤ 1 := by
  constructor
  · unfold traceDist
    positivity
  · apply (outer_test_iff ha hb).mpr
    intro E he
    have h := (frame_trace_test ha.1 he).2
    rw [ha.2,Complex.one_re] at h
    rw [Matrix.sub_mul,trace_sub,Complex.sub_re]
    exact (sub_le_self _ (frame_trace_test hb.1 he).1).trans h

theorem outer_bound_iff (m : OuterModel X Y o P Q) (r : ℝ) :
    r ∈ outerBounds X Y m.target o ↔
      ∃ D : Sq J, ∃ hd : D ∈ outerDomain Q, ∀ i, outerError m D hd i ≤ r := by
  constructor
  · rintro ⟨Z,hz,e,h,b⟩
    obtain ⟨D,hd,c⟩ := outer_no_loss m hz e h
    exact ⟨D,hd,fun i => (c i).trans (b i)⟩
  · rintro ⟨D,hd,b⟩
    refine ⟨_,outer_model_state m hd,?_,outer_exact_return o m.input (outer_model_prepare m hd),?_⟩
    · rw [outer_mass_origin m,outer_mix_zero]
    · intro i
      exact (outer_error_formula m hd i).trans_le (b i)

theorem outer_bound_tests (m : OuterModel X Y o P Q) :
    outerBounds X Y m.target o = outerThreshold Q (Y o) Y (outerMass P X) := by
  ext r
  rw [outer_bound_iff m]
  constructor
  · rintro ⟨D,hd,b⟩
    have t (i) := (outer_error_formula m hd i).trans_le (b i)
    exact ⟨(outer_distance_bounds (outer_model_state m hd o) (m.target o)).1.trans (t o),
      D,hd,fun i => (outer_test_iff (outer_model_state m hd i) (m.target i)).mp (t i)⟩
  · rintro ⟨_,D,hd,b⟩
    exact ⟨D,hd,fun i => (outer_error_formula m hd i).symm.trans_le
      ((outer_test_iff (outer_model_state m hd i) (m.target i)).mpr (b i))⟩

theorem outer_minimum (m : OuterModel X Y o P Q) :
    ∃ r : ℝ, IsLeast (outerBounds X Y m.target o) r := by
  have h : 1 ∈ outerBounds X Y m.target o := by
    have z : (0 : Sq J) ∈ outerDomain Q := ⟨PosSemidef.zero,by simp,by simp⟩
    exact (outer_bound_iff m 1).mpr ⟨0,z,fun i => (outer_error_formula m z i).symm.trans_le
      (outer_distance_bounds (outer_model_state m z i) (m.target i)).2⟩
  rw [outer_bound_tests m] at h ⊢
  let S := outerThreshold Q (Y o) Y (outerMass P X)
  have hb : BddBelow S := ⟨0,fun _ hr => hr.1⟩
  exact ⟨sInf S,(outer_threshold_closed Q (Y o) Y (outerMass P X)).csInf_mem ⟨1,h⟩ hb,
    fun _ hx => csInf_le hb hx⟩

/-- One matrix minimizes the worst error among all finite common-support
catalysts. A single unassisted channel achieves this minimum. -/
theorem outer_optimum (m : OuterModel X Y o P Q) :
    ∃ D : Sq J, ∃ hd : D ∈ outerDomain Q,
      Exact X (fun i => outerMix (Y o) (outerMass P X i) D) ∧
      outerMix (Y o) (outerMass P X o) D = Y o ∧
      ∃ r : ℝ, IsLeast (outerBounds X Y m.target o) r ∧
        IsLUB (Set.range (outerError m D hd)) r := by
  obtain ⟨r,hr⟩ := outer_minimum m
  obtain ⟨D,hd,e⟩ := (outer_bound_iff m r).mp hr.1
  refine ⟨D,hd,outer_model_prepare m hd,by rw [outer_mass_origin m,outer_mix_zero],
    r,hr,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact e i
  · intro b hb
    exact hr.2 ((outer_bound_iff m b).mpr ⟨D,hd,fun i => hb ⟨i,rfl⟩⟩)

end QuantumCommon
