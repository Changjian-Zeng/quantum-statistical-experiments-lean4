import QuantumSpectral.MeetHull
import QuantumSpectral.OpenScores

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

variable {S T : Set (Space d)} {X C : Space d}

theorem meet_scale (pb : B.PosSemidef) (pc : C.PosSemidef) (r s : ℝ) :
    overlapDim (Real.exp r • B) (Real.exp s • C) = overlapDim B C := by
  obtain ⟨R,eq,_,ir,_⟩ := meet_decay pb pc
  have h := meet_rank (pb.smul (Real.exp_pos r).le) (pc.smul (Real.exp_pos s).le)
    (R := R) (by simpa only [supportProj, moment_exp_scale pb, moment_exp_scale pc, zero_mul,
      Real.exp_zero,one_smul] using eq) ir
  exact h.symm.trans (meet_rank pb pc eq ir)

theorem meet_positive (pb : B.PosSemidef) (pc : C.PosSemidef) :
    Positive.PositiveFamily {B,C} := by
  refine ⟨?_,(finite_singleton C).insert B |>.isCompact⟩
  simp [pb,pc]

theorem meet_rate (hx : X ∈ flatStates d) (pb : B.PosSemidef) (pc : C.PosSemidef)
    (rk : overlapDim B C ≤ 1) (r : ℝ) :
    strongRate {X} {B,C} r = max (strongRate {X} {B} r) (strongRate {X} {C} r) := by
  have eq (a : ℝ) : a ≤ strongRate {X} {B,C} r ↔
      a ≤ max (strongRate {X} {B} r) (strongRate {X} {C} r) := by
    obtain ⟨Y,hy⟩ := gram_root (hx.1.smul (Real.exp_pos a).le)
    rw [le_max_iff,← Positive.gram_rate hx (meet_positive pb pc) r a hy,
      ← Positive.gram_rate hx (T := {B}) ⟨by simpa using pb, isCompact_singleton⟩ r a hy,
      ← Positive.gram_rate hx (T := {C}) ⟨by simpa using pc, isCompact_singleton⟩ r a hy]
    have h := meet_hull_eq (pb.smul (Real.exp_pos r).le) (pc.smul (Real.exp_pos r).le)
      ((meet_scale pb pc r r).le.trans rk)
    simp only [augmentedTests,image_insert_eq,image_singleton,two_gram_eq,h,mem_union]
    rfl
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem meet_family (hs : StateFamily S) (cs : IsCompact S) (pb : B.PosSemidef)
    (pc : C.PosSemidef) (rk : overlapDim B C ≤ 1) (r : ℝ) :
    strongRate S {B,C} r = max (strongRate S {B} r) (strongRate S {C} r) := by
  have u : Positive.PositiveFamily {B} := ⟨by simpa using pb, isCompact_singleton⟩
  have v : Positive.PositiveFamily {C} := ⟨by simpa using pc, isCompact_singleton⟩
  apply le_antisymm
  · obtain ⟨X,hx,e⟩ := Positive.hardest_single hs (meet_positive pb pc) cs r
    rw [e,meet_rate (hs.2 X hx) pb pc rk]
    exact max_le_max (point_rate_le hs u hx r) (point_rate_le hs v hx r)
  apply max_le
  · obtain ⟨X,hx,e⟩ := Positive.hardest_single hs u cs r
    rw [e]
    have b := point_rate_le hs (meet_positive pb pc) hx r
    rw [meet_rate (hs.2 X hx) pb pc rk] at b
    exact le_max_left _ _ |>.trans b
  · obtain ⟨X,hx,e⟩ := Positive.hardest_single hs v cs r
    rw [e]
    have b := point_rate_le hs (meet_positive pb pc) hx r
    rw [meet_rate (hs.2 X hx) pb pc rk] at b
    exact le_max_right _ _ |>.trans b

theorem meet_tight (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (rk : overlapDim B C ≤ 1) (r : ℝ) :
    sSup (familyValues openValues S {B,C} r) = sInf (strictCosts S {B,C} r) := by
  have ct := ((finite_singleton C).insert B).isCompact
  have hb : B ∈ ({B,C} : Set (Space d)) := by simp
  have hc : C ∈ ({B,C} : Set (Space d)) := by simp
  rw [family_value_eq hs ht cs ct,(strict_infimum hs ht r).2.2.1]
  have h := best_witness hs ht cs ct r
  apply le_antisymm h.2.1
  rw [meet_family hs cs (ht.2 B hb).1 (ht.2 C hc).1 rk]
  exact max_le (h.1.2 ⟨B,bare_member ht hb,rfl⟩) (h.1.2 ⟨C,bare_member ht hc,rfl⟩)

theorem pair_supremum (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (dom : ∀ G ∈ bareRegion {B,C}, G ≤ B ∨ G ≤ C) (r : ℝ) :
    sSup (familyValues openValues S {B,C} r) =
      max (strongRate S {B} r) (strongRate S {C} r) := by
  have ct := ((finite_singleton C).insert B).isCompact
  have hb : B ∈ ({B,C} : Set (Space d)) := by simp
  have hc : C ∈ ({B,C} : Set (Space d)) := by simp
  rw [family_value_eq hs ht cs ct]
  have h := best_witness hs ht cs ct r
  refine le_antisymm ?_ (max_le (h.1.2 ⟨B,bare_member ht hb,rfl⟩)
    (h.1.2 ⟨C,bare_member ht hc,rfl⟩))
  obtain ⟨G,hg,e⟩ := h.1.1
  rw [← e]
  rcases dom G hg with b|c
  · exact (family_label_le hs (ht.single hb) cs isCompact_singleton
      ((bare_singleton_iff (ht.2 B hb).1 hg.1).mpr b) r).trans (le_max_left _ _)
  · exact (family_label_le hs (ht.single hc) cs isCompact_singleton
      ((bare_singleton_iff (ht.2 C hc).1 hg.1).mpr c) r).trans (le_max_right _ _)

end QuantumSpectral
