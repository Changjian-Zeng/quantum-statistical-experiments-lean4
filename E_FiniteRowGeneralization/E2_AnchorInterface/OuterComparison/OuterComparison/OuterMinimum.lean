import OuterComparison.OuterAllocation

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}
variable {G : Type} {g : τ → G} {F : G → Sq J}

variable {S : (τ → Sq J) → Prop}

theorem outer_levels_closed (m : OuterAllocation X Y o P Q g S) :
    IsClosed (outerLevels Y m.target o S) := by
  suffices outerLevels Y m.target o S = {r : ℝ | 0 ≤ r ∧ ∃ D : G → Sq J,
      (∀ a, D a ∈ outerDomain Q) ∧ ∀ i (E : Sq J), BinaryEffect E →
        ((outerMix (Y o) (outerMass P X i) (D (g i)) - Y i) * E).trace.re ≤ r} by
    rw [this]
    exact outer_group_closed Q (Y o) Y (outerMass P X) g
  ext r
  constructor
  · rintro ⟨Z,hz,e,h,b⟩
    obtain ⟨F,hf,t⟩ := outer_candidate_improve m hz e h
    refine ⟨(outer_distance_bounds (hz o) (m.target o)).1.trans (b o),F,hf,fun i => ?_⟩
    exact (outer_test_iff (outer_candidate_state m hf i) (m.target i)).mp ((t i).trans (b i))
  · rintro ⟨_,F,hf,t⟩
    exact ⟨_,outer_candidate_state m hf,outer_candidate_origin m F,m.prepare F hf,fun i =>
      (outer_test_iff (outer_candidate_state m hf i) (m.target i)).mpr (t i)⟩

theorem outer_levels_min (m : OuterAllocation X Y o P Q g S) :
    ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧ IsLeast (outerLevels Y m.target o S) r := by
  have zero : ∀ _a : G, (0 : Sq J) ∈ outerDomain Q :=
    fun _ => ⟨PosSemidef.zero,by simp,by simp⟩
  have one : 1 ∈ outerLevels Y m.target o S :=
    ⟨_,outer_candidate_state m zero,outer_candidate_origin m _,m.prepare _ zero,
      fun i => (outer_distance_bounds (outer_candidate_state m zero i) (m.target i)).2⟩
  have low : (0:ℝ) ∈ lowerBounds (outerLevels Y m.target o S) := by
    rintro r ⟨Z,hz,_,_,b⟩
    exact (outer_distance_bounds (hz o) (m.target o)).1.trans (b o)
  have bdd : BddBelow (outerLevels Y m.target o S) := ⟨0,low⟩
  have a := (outer_levels_closed m).csInf_mem ⟨1,one⟩ bdd
  exact ⟨_,⟨low a,csInf_le bdd one⟩,a,fun _ h => csInf_le bdd h⟩

theorem outer_levels_zero (m : OuterAllocation X Y o P Q g S) :
    S Y ↔ 0 ∈ outerLevels Y m.target o S := by
  constructor
  · intro h
    exact ⟨Y,m.target,rfl,h,fun i =>
      (outer_test_iff (m.target i) (m.target i)).mpr (fun E _ => by simp)⟩
  · rintro ⟨Z,hz,_,h,b⟩
    have e : Z = Y := funext fun i => outer_distance_zero (hz i) (m.target i) (b i)
    exact e ▸ h

theorem outer_levels_limit (m : OuterAllocation X Y o P Q g S) :
    S Y ↔ ∀ ε : ℝ, 0 < ε → OuterNear Y m.target o S ε := by
  constructor
  · intro h ε hε
    obtain ⟨Z,hz,e,s,b⟩ := (outer_levels_zero m).mp h
    exact ⟨Z,hz,e,s,fun i => (b i).trans_lt hε⟩
  · intro h
    obtain ⟨r,hr,u⟩ := outer_levels_min m
    by_cases t : r = 0
    · exact (outer_levels_zero m).mpr (t ▸ u.1)
    have p := lt_of_le_of_ne hr.1 (Ne.symm t)
    obtain ⟨Z,hz,e,s,b⟩ := h (r/2) (half_pos p)
    exact ((half_lt_self p).not_ge (u.2 ⟨Z,hz,e,s,fun i => (b i).le⟩)).elim

theorem outer_levels_strict [Fintype τ] (m : OuterAllocation X Y o P Q g S) {r : ℝ}
    (l : IsLeast (outerLevels Y m.target o S) r) (ε : ℝ) :
    OuterNear Y m.target o S ε ↔ r < ε := by
  constructor
  · rintro ⟨Z,hz,e,h,b⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => traceDist (Z j) (Y j) (hz j).1.1 (m.target j).1.1) ⟨o,Finset.mem_univ o⟩
    exact (l.2 ⟨Z,hz,e,h,fun j => hi j (Finset.mem_univ j)⟩).trans_lt (b i)
  · intro h
    obtain ⟨Z,hz,e,s,b⟩ := l.1
    exact ⟨Z,hz,e,s,fun i => (b i).trans_lt h⟩

theorem outer_levels_optimum [Fintype τ] (m : OuterAllocation X Y o P Q g S) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, IsLeast (outerLevels Y m.target o S) r ∧
      IsLeast {t : ℝ | OuterFeasible X Y o P Q g t} r ∧
      (∀ ε : ℝ, OuterNear Y m.target o S ε ↔ r < ε) ∧
      ∃ F : G → Sq J, ∃ hf : ∀ a, F a ∈ outerDomain Q,
        S (outerCandidate X Y o P g F) ∧ outerCandidate X Y o P g F o = Y o ∧
        ∀ i, traceDist (outerCandidate X Y o P g F i) (Y i)
          (outer_candidate_state m hf i).1.1 (m.target i).1.1 ≤ r := by
  obtain ⟨r,hr,l⟩ := outer_levels_min m
  obtain ⟨Z,hz,e,s,b⟩ := l.1
  obtain ⟨F,hf,t⟩ := outer_candidate_improve m hz e s
  exact ⟨r,hr,l,⟨(outer_allocation_sdp m r).mp l.1,
    fun a h => l.2 ((outer_allocation_sdp m a).mpr h)⟩,outer_levels_strict m l,
    F,hf,m.prepare F hf,outer_candidate_origin m F,fun i => (t i).trans (b i)⟩

theorem outer_common_near (X : τ → Sq I) (hy : ∀ i, IsQuantumState (Y i)) (o : τ) (ε : ℝ) :
    NearCommonReturn X Y hy o ε ↔ OuterNear Y hy o (OuterReturn X) ε := by
  constructor
  · rintro ⟨H,f,d,K,hk,hs,Z,hz,e,b,h⟩
    exact ⟨Z,hz,e,⟨H,f,d,K,hk,hs,h⟩,b⟩
  · rintro ⟨Z,hz,e,⟨H,f,d,K,hk,hs,h⟩,b⟩
    exact ⟨H,f,d,K,hk,hs,Z,hz,e,b,h⟩

theorem outer_common_optimum [Fintype τ] (m : OuterFrame X Y o P Q) :
    ∃ g : τ → τ, OuterClasses (outerPart P X) g ∧
      ∃ r ∈ Set.Icc (0:ℝ) 1, IsLeast (outerBounds X Y m.target o) r ∧
        IsLeast {t : ℝ | OuterFeasible X Y o P Q g t} r ∧
        (∀ ε : ℝ, NearCommonReturn X Y m.target o ε ↔ r < ε) ∧
        ∃ F : τ → Sq J, ∃ hf : ∀ a, F a ∈ outerDomain Q,
          Exact X (outerCandidate X Y o P g F) ∧ outerCandidate X Y o P g F o = Y o ∧
          ∀ i, traceDist (outerCandidate X Y o P g F i) (Y i)
            (outer_group_state m hf g i).1.1 (m.target i).1.1 ≤ r := by
  obtain ⟨g,hg⟩ := outer_classes m
  obtain ⟨r,hr,l,s,b,F,hf,_,e,t⟩ := outer_levels_optimum (outer_common_allocation m hg)
  exact ⟨g,hg,r,hr,l,s,fun ε => (outer_common_near X m.target o ε).trans (b ε),
    F,hf,outer_group_measure m hg hf,e,t⟩

end QuantumCommon
