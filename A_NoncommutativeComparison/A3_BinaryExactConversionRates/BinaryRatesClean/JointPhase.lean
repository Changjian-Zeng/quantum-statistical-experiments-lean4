import ReadMatrix

noncomputable section
namespace CircleRead
open SphereMoments MeasureTheory

variable {L : Type}

def joinLabel (k j : PhaseLabel L) : PhaseLabel (L × L) where
  pick w := (k.pick w, j.pick w)
  meas := by
    rintro ⟨a,b⟩
    simp only [Prod.mk.injEq]
    exact (k.meas a).inter (j.meas b)

def gapMass (k j : PhaseLabel L) : ℝ :=
  (directions Unit).real {w | k.pick w ≠ j.pick w}

variable [Fintype L]

theorem freq_first (k j : PhaseLabel L) (l : L) :
    ∑ b, freq (joinLabel k j) (l,b) = freq k l := by
  classical
  have h := (integral_freq (joinLabel k j) (fun p => if p.1 = l then 1 else 0)).symm.trans
    (integral_freq k (fun a => if a = l then 1 else 0))
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h
  simpa [mul_ite] using h

theorem freq_second (k j : PhaseLabel L) (l : L) :
    ∑ a, freq (joinLabel k j) (a,l) = freq j l := by
  classical
  have h := (integral_freq (joinLabel k j) (fun p => if p.2 = l then 1 else 0)).symm.trans
    (integral_freq j (fun b => if b = l then 1 else 0))
  rw [Fintype.sum_prod_type] at h
  simpa [mul_ite] using h

theorem gap_meas (k j : PhaseLabel L) : MeasurableSet {w | k.pick w ≠ j.pick w} := by
  have e : {w | k.pick w ≠ j.pick w} = ⋃ l, {w | k.pick w = l ∧ j.pick w ≠ l} := by
    ext w
    simp [ne_comm]
  rw [e]
  exact MeasurableSet.iUnion fun l => (k.meas l).inter (j.meas l).compl

theorem gap_sum (k j : PhaseLabel L) :
    gapMass k j = ∑ l, (directions Unit).real {w | k.pick w = l ∧ j.pick w ≠ l} := by
  classical
  let _ := directions_prob Unit
  let S := fun l => {w | k.pick w = l ∧ j.pick w ≠ l}
  have m (l) : MeasurableSet (S l) := (k.meas l).inter (j.meas l).compl
  let f := fun l => Set.indicator (S l) (fun _ => (1 : ℝ))
  have i (l) : Integrable (f l) (directions Unit) := (integrable_const _).indicator (m l)
  have eq : Set.indicator {w | k.pick w ≠ j.pick w} (1 : (Unit → ℂ) → ℝ) =
      (fun w => ∑ l, f l w) := by
    funext w
    rw [Finset.sum_eq_single_of_mem (k.pick w) (Finset.mem_univ _)]
    · simp [f, S, Set.indicator, ne_comm]
    intro l _ h
    exact Set.indicator_of_notMem (show w ∉ S l from fun a => h a.1.symm) _
  rw [gapMass, ← integral_indicator_one (gap_meas k j), eq,
    integral_finsetSum _ (fun l _ => i l)]
  exact Finset.sum_congr rfl fun l _ => integral_indicator_one (m l)

theorem gap_slope [DecidableEq L] (k j : PhaseLabel L) (c : ℝ) :
    CircleLimits.slope (freq (joinLabel k j)) (fun p => if p.1 = p.2 then 0 else c) =
      c * gapMass k j := by
  rw [CircleLimits.slope, ← integral_freq]
  have eq : (fun w => if k.pick w = j.pick w then 0 else c) =
      Set.indicator {w | k.pick w ≠ j.pick w} (fun _ => c) := by
    funext w
    by_cases e : k.pick w = j.pick w <;> simp [Set.indicator, e]
  change (∫ w, (if k.pick w = j.pick w then 0 else c) ∂directions Unit) = _
  rw [eq, integral_indicator_const c (gap_meas k j), smul_eq_mul, mul_comm, gapMass]

end CircleRead

#print axioms CircleRead.joinLabel
#print axioms CircleRead.gapMass
#print axioms CircleRead.freq_first
#print axioms CircleRead.freq_second
#print axioms CircleRead.gap_meas
#print axioms CircleRead.gap_sum
#print axioms CircleRead.gap_slope
