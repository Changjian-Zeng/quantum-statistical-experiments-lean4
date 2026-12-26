import QuantumSpectral.MetricGapEdge
import QuantumSpectral.LinearPeakDisk
import QuantumSpectral.FarThresholdHausdorff
import QuantumSpectral.CrossLaw

/-! The loss curve is attained at every distance and every threshold. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {a b : ℝ}

theorem latitude_family (h : a^2+b^2=1) : StateFamily (range (latitude a b)) := by
  refine ⟨range_nonempty _,?_⟩
  rintro _ ⟨z,rfl⟩
  exact latitude_state h z

theorem latitude_distance (h : a^2+b^2=1) (hb : 0 ≤ b) :
    distTo (phaseState 0) (range (latitude a b)) = 2*b := by
  apply le_antisymm
  · exact (distTo_le _ (mem_range_self 1)).trans_eq (latitude_length h hb 1)
  · apply le_csInf ((range_nonempty _).image _)
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact (latitude_length h hb z).ge

theorem latitude_curve (h : a^2+b^2=1) (ha : 0 ≤ a) (r : ℝ) :
    r - strongRate {phaseState 0} (range (latitude a b)) r = cappedLog r (a^2) := by
  have st := latitude_family h
  have ct := isCompact_range (latitude_continuous a b)
  have hx : phaseState 0 ∈ flatStates 2 := ⟨phase_positive 0,phase_center_trace⟩
  have hf : a = topOverlap (phaseState 0) (range (latitude a b)) :=
    (latitude_overlap ha (Subset.rfl) (range_nonempty _)).symm
  rcases le_or_gt (a^2) (Real.exp (-r)) with lo|hi
  · exact (profile_cases hx st ct center_section hf r).mpr (Or.inl lo)
  · apply (profile_exact hx st ct hf hi).mpr
    rw [center_sqrt]
    intro p pp u hu
    apply latitude_hull a b p pp u
    rintro X ⟨Y,hY,k⟩
    exact hu X ⟨Y,pool_inclusion _ _ hY,k⟩

theorem latitude_split (h : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b)
    (hr : Real.exp (-r) < a^2) :
    0 < strongRate {phaseState 0} (range (latitude a b)) r ∧
    ∀ F ⊆ range (latitude a b), F.Finite → F.Nonempty → strongRate {phaseState 0} F r = 0 := by
  have t := latitude_curve h ha.le r
  rw [cappedLog,max_eq_right hr.le] at t
  have l := (Real.lt_log_iff_exp_lt (by positivity : 0 < a^2)).mpr hr
  exact ⟨by linarith, fun _ sub fin ne => latitude_finite_rate h hb sub fin ne r⟩

theorem enlarge_family (ha : A ∈ flatStates m) (ht : StateFamily T) :
    StateFamily (insert A T) := by
  refine ⟨insert_nonempty _ _,?_⟩
  rintro Z (rfl|h)
  · exact ha
  · exact ht.2 _ h

theorem insert_gap (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T) (hr : 0 ≤ r) :
    sSup (absoluteDifferences (insert A T) T r) = r - strongRate {A} T r := by
  have hs := enlarge_family ha ht
  have n : 0 ≤ r - strongRate {A} T r := by
    have l := rate_upper (hs.single (mem_insert _ _)) ht r
    rw [max_eq_right hr] at l
    exact sub_nonneg.mpr l
  have mono : ∀ X ∈ flatStates m, strongRate {X} T r ≤ strongRate {X} (insert A T) r := by
    intro X hx
    apply (strong_power hx hs (ct.insert A) r _).1.mpr
    intro k f hf
    obtain ⟨⟨Y,hY⟩,l⟩ := (strong_power hx ht ct r _).1.mp le_rfl k f hf
    refine ⟨⟨Y,?_⟩,l⟩
    rcases hY with h|⟨Z,hz,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨Z,mem_insert_of_mem _ hz,rfl⟩
  have g := readback_gap hs ht (ct.insert A) ct hr
  have u : ∀ X ∈ T, strongRate {X} T r = r := by
    intro X hx
    have t := rate_upper (ht.single hx) ht r
    rw [max_eq_right hr] at t
    exact le_antisymm t ((strong_power (ht.2 _ hx) ht ct r _).1.mpr
      (fun _ _ _ => ⟨⟨_,Or.inr ⟨X,hx,rfl⟩⟩,le_rfl⟩))
  have z : sSup (sourceDifferences (insert A T) T r) ≤ r - strongRate {A} T r := by
    apply g.1.2
    rintro _ ⟨X,hx,rfl⟩
    rcases hx with rfl|hx
    · exact le_rfl
    · change r - strongRate {X} T r ≤ _
      rw [u X hx,sub_self]
      exact n
  have lub : IsLUB (absoluteDifferences (insert A T) T r) (r - strongRate {A} T r) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      change |strongRate {X} (insert A T) r - strongRate {X} T r| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr (mono X hx))]
      exact (g.2.1.1 ⟨X,hx,rfl⟩).trans z
    · intro v hv
      apply (g.1.1 ⟨A,mem_insert _ _,rfl⟩).trans
      apply g.2.1.2
      rintro _ ⟨X,hx,rfl⟩
      exact (le_abs_self _).trans (hv ⟨X,hx,rfl⟩)
  exact lub.csSup_eq ⟨_,A,ha,rfl⟩

end QuantumSpectral
