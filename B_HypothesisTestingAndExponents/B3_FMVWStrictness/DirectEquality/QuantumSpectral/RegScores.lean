import QuantumSpectral.RegMax

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

variable {C : Space d}

theorem weighted_single_mono (pm : M ∈ flatStates d) (px : X.PosSemidef) (py : Y.PosSemidef)
    (le : X ≤ Y) (r : ℝ) : strongRate {M} {X} r ≤ strongRate {M} {Y} r := by
  have pos (Z : Space d) (pz : Z.PosSemidef) : Positive.PositiveFamily {Z} :=
    ⟨by rintro G rfl; exact pz,isCompact_singleton⟩
  have a := (Positive.strong_power pm (pos X px) r (strongRate {M} {X} r)).1.mp le_rfl
  apply (Positive.strong_power pm (pos Y py) r _).1.mpr
  rw [augmentedTests,image_singleton] at a ⊢
  intro n f hf
  obtain ⟨⟨U,hu⟩,u⟩ := a n f hf
  rcases hu with v | v
  · exact ⟨⟨U,Or.inl v⟩,u⟩
  obtain rfl := mem_singleton_iff.mp v
  have pr := (Real.exp_pos r).le
  exact ⟨⟨_,Or.inr (mem_singleton _)⟩, u.trans
    (hf.order (px.smul pr) (py.smul pr) (smul_le_smul_of_nonneg_left le pr))⟩

def meanSet (B C : Space d) := weightedMean B C '' Icc (0:ℝ) 1

theorem mean_inside (ht : StateFamily {B,C}) : meanSet B C ⊆ bareRegion {B,C} := by
  rintro G ⟨h,hh,rfl⟩
  exact weighted_bare (bare_member ht (by simp)) (bare_member ht (by simp)) hh

theorem mean_scores (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (r : ℝ) :
    IsLUB (scoresOn S (meanSet B C) r) (sSup (oneRates S {B,C} r)) := by
  have ct := ((finite_singleton C).insert B).isCompact
  constructor
  · rintro a ⟨U,u,V,v,h⟩
    exact (family_supremum hs ht cs ct r).1 ⟨U,mean_inside ht u,V,v,h⟩
  intro b ub
  obtain ⟨G,hg,k⟩ := (best_witness hs ht cs ct r).1.1
  obtain ⟨_,h,hh,le⟩ := (weighted_domination (ht.2 B (by simp)).1 (ht.2 C (by simp)).1).mp hg
  have w : weightedMean B C h ∈ meanSet B C := ⟨h,hh,rfl⟩
  have hw := mean_inside ht w
  obtain ⟨M,hm,e⟩ := Positive.hardest_single hs (pos_of_bare hg) cs r
  change strongRate S {G} r = _ at k
  rw [← k,e]
  exact (weighted_single_mono (hs.2 M hm) hg.1 hw.1 le r).trans
    ((open_rate hw.1 (bare_le_one ht hw) (hs.2 M hm) r).2 (fun a h => ub ⟨_,w,M,hm,h⟩))

theorem mean_exact (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (r : ℝ) :
    sSup (scoresOn S (meanSet B C) r) = sSup (familyValues openValues S {B,C} r) := by
  rw [family_value_eq hs ht cs ((finite_singleton C).insert B).isCompact]
  obtain ⟨M,hm⟩ := hs.1
  exact (mean_scores hs cs ht r).csSup_eq
    ⟨0,_,⟨0,by simp,rfl⟩,M,hm,Or.inl rfl⟩

end QuantumSpectral

#print axioms QuantumSpectral.weighted_single_mono
#print axioms QuantumSpectral.meanSet
#print axioms QuantumSpectral.mean_inside
#print axioms QuantumSpectral.mean_scores
#print axioms QuantumSpectral.mean_exact
