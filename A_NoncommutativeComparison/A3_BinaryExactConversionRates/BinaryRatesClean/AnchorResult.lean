import AnchorSystem
import AnchorTwinSeparate
import AnchorTwinLevel
import AnchorFreePower
import AnchorFixedCycle

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

open scoped NNReal
open Filter Topology
universe v
variable {B : Type v} [CommSemiring B] [Algebra ℝ≥0 B] {μ : B →+* ℝ}
    {R : B → B → Prop} {u : ℝ → B} {x y : B} {t r : ℝ}

theorem exact_cost (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1) :
    ∃ r, IsGreatest (sourceSlopes μ R u x y) r ∧ IsGLB (sourceAux R u x y) r ∧
      Tendsto (fun n : ℕ => sInf (sourcePowers R u x y n) / (n:ℝ)) atTop (𝓝 r) ∧
      IsGLB (Set.range (fun n : ℕ => sInf (sourcePowers R u x y (n+1)) / ((n:ℝ)+1))) r := by
  obtain ⟨a,g,l⟩ := source_max h nx ny
  exact ⟨a,g,l,costs_tendsto _ _ (fun n _ => source_ne h nx ny n)
    (fun _ _ _ ht => source_lower h nx ny ht g.1)
    (fun _ ht => source_strict h nx ny g.2 ht)⟩

theorem power_min (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1)
    (closed : ∀ n, 0 < n → IsClosed (sourcePowers R u x y n)) (n : ℕ) (hn : 0 < n) :
    sInf (sourcePowers R u x y n) ∈ sourcePowers R u x y n := by
  obtain ⟨a,g,_⟩ := source_max h nx ny
  exact costs_attain _ a (fun m _ => source_ne h nx ny m)
    (fun _ _ _ ht => source_lower h nx ny ht g.1) closed n hn

theorem test_iff_powers (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1) :
    r ∈ upperBounds (sourceSlopes μ R u x y) ↔
      ∀ t > r, ∃ n : ℕ, 0 < n ∧ R (x^n) (u ((n:ℝ)*t) * y^n) := by
  constructor
  · intro b t ht
    exact ((eventually_gt_atTop 0).and (source_strict h nx ny b ht)).exists
  · intro q s hs
    by_contra! bad
    obtain ⟨t,ht,g⟩ := exists_between bad
    obtain ⟨n,hn,v⟩ := q t ht
    have aux : (n:ℝ) * s ≤ (n:ℝ) * t := source_lower h nx ny (n:=n) v hs
    exact (mul_lt_mul_of_pos_left g (Nat.cast_pos.mpr hn)).not_ge aux

theorem test_iff_tail (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1) :
    r ∈ upperBounds (sourceSlopes μ R u x y) ↔
      ∀ t > r, ∀ᶠ n : ℕ in atTop, R (x^n) (u ((n:ℝ)*t) * y^n) := by
  refine ⟨fun b _ lt => source_strict h nx ny b lt,fun q => ?_⟩
  exact (test_iff_powers h nx ny).mpr fun _ lt => ((eventually_gt_atTop 0).and (q _ lt)).exists

theorem test_iff_samples (h : AnchorSystem μ R u) (nx : μ x = 1) (ny : μ y = 1) :
    0 ∈ upperBounds (sourceSlopes μ R u x y) ↔
      ∀ η : ℝ, 0 < η → ∀ M : ℕ, 0 < M →
        ∃ n : ℕ, M ≤ n ∧ R (x^n) (u ((n:ℝ)*η) * y^n) := by
  refine ⟨fun b η hp M _ => ((eventually_ge_atTop M).and (source_strict h nx ny b hp)).exists,
    fun q => (test_iff_powers h nx ny).mpr ?_⟩
  intro t ht
  exact q t ht 1 Nat.one_pos

end AnchorRates
#print axioms AnchorRates.exact_cost
#print axioms AnchorRates.power_min
#print axioms AnchorRates.test_iff_powers
#print axioms AnchorRates.test_iff_tail
#print axioms AnchorRates.test_iff_samples

