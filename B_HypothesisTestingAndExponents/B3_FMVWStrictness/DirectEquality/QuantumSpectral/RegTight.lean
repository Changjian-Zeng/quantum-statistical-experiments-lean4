import QuantumSpectral.RegExtended

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

variable {C : Space d}

theorem mean_single_le (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (hm : M ∈ S) (hh : h ∈ Icc (0:ℝ) 1) (r : ℝ) :
    strongRate {M} {weightedMean C B h} r ≤ sSup (oneRates S {B,C} r) := by
  have w : weightedMean C B h ∈ meanSet B C :=
    ⟨1-h,⟨by linarith [hh.2],by linarith [hh.1]⟩,
      (weighted_swap (ht.2 C (by simp)).1 (ht.2 B (by simp)).1 hh).symm⟩
  have hw := mean_inside ht w
  exact (open_rate hw.1 (bare_le_one ht hw) (hs.2 M hm) r).2
    (fun a k => (mean_scores hs cs ht r).1 ⟨_,w,M,hm,k⟩)

theorem mean_attains (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (r : ℝ) : ∃ M ∈ S, ∃ h ∈ Icc (0:ℝ) 1,
      strongRate {M} {weightedMean C B h} r = sSup (oneRates S {B,C} r) := by
  have ct := ((finite_singleton C).insert B).isCompact
  obtain ⟨G,hg,k⟩ := (best_witness hs ht cs ct r).1.1
  obtain ⟨_,h,hh,le⟩ := (weighted_domination (ht.2 B (by simp)).1 (ht.2 C (by simp)).1).mp hg
  obtain ⟨M,hm,e⟩ := Positive.hardest_single hs (pos_of_bare hg) cs r
  have th : 1-h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  refine ⟨M,hm,1-h,th,le_antisymm (mean_single_le hs cs ht hm th r) ?_⟩
  change strongRate S {G} r = _ at k
  rw [← k,e,← weighted_swap (ht.2 B (by simp)).1 (ht.2 C (by simp)).1 hh]
  exact weighted_single_mono (hs.2 M hm) hg.1
    (weighted_pos (ht.2 B (by simp)).1 (ht.2 C (by simp)).1 hh) le r

theorem weighted_tight (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C})
    (r : ℝ) :
    sSup (pairScores S B C r) ≤ sInf (strictCosts S {B,C} r) ∧
    (sSup (pairScores S B C r) = sInf (strictCosts S {B,C} r) ↔
      ∃ M ∈ S, ∃ h ∈ Icc (0:ℝ) 1, strongRate {M} {weightedMean C B h} r =
        strongRate S {B,C} r) := by
  have ct := ((finite_singleton C).insert B).isCompact
  rw [pair_value hs cs ht,family_value_eq hs ht cs ct,(strict_infimum hs ht r).2.2.1]
  have le := (best_witness hs ht cs ct r).2.1
  refine ⟨le,fun eq => ?_,?_⟩
  · rw [← eq]
    exact mean_attains hs cs ht r
  rintro ⟨M,hm,h,hh,k⟩
  exact le_antisymm le (k ▸ mean_single_le hs cs ht hm hh r)

theorem x169_tight (hs : StateFamily {M,X}) (ht : StateFamily {B,C}) (r : ℝ) :
    sInf (strictSubCosts {M,X} {B,C} r) = sInf (strictCosts {M,X} {B,C} r) ∧
    x169 M X B C r ≤ ↑(sInf (strictCosts {M,X} {B,C} r)) ∧
    (x169 M X B C r = ↑(sInf (strictCosts {M,X} {B,C} r)) ↔
      ∃ Z ∈ ({M,X} : Set (Space d)), ∃ h ∈ Icc (0:ℝ) 1,
      strongRate {Z} {weightedMean C B h} r = strongRate {M,X} {B,C} r) := by
  have cs := ((finite_singleton X).insert M).isCompact
  refine ⟨(strict_infimum hs ht r).2.2.2.trans (strict_infimum hs ht r).2.2.1.symm,?_⟩
  rw [x169_exact hs ht,← pair_value hs cs ht,EReal.coe_le_coe_iff,EReal.coe_eq_coe_iff]
  exact weighted_tight hs cs ht r

theorem x169_meet (hs : StateFamily {M,X}) (ht : StateFamily {B,C})
    (k : overlapDim B C ≤ 1) (r : ℝ) :
    x169 M X B C r = ↑(sInf (strictCosts {M,X} {B,C} r)) := by
  rw [x169_exact hs ht,meet_tight hs ((finite_singleton X).insert M).isCompact ht k]

theorem pair_universal (ht : StateFamily {B,C}) (r : ℝ) :
    (∀ S, StateFamily S → IsCompact S →
      sSup (pairScores S B C r) = sInf (strictCosts S {B,C} r)) ↔
        hull (schattenUnion {B,C} r) = schattenUnion {B,C} r := by
  rw [← universal_tight ht ((finite_singleton C).insert B).isCompact]
  exact ⟨fun k U hu cu => by rw [← pair_value hu cu ht]; exact k U hu cu,
    fun k U hu cu => by rw [pair_value hu cu ht]; exact k U hu cu⟩

end QuantumSpectral

#print axioms QuantumSpectral.mean_single_le
#print axioms QuantumSpectral.mean_attains
#print axioms QuantumSpectral.weighted_tight
#print axioms QuantumSpectral.x169_tight
#print axioms QuantumSpectral.x169_meet
#print axioms QuantumSpectral.pair_universal
