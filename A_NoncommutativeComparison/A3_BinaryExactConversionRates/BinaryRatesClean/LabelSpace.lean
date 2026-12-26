import ReadCriterion

noncomputable section
namespace CircleRead
open SphereCalculus SphereMoments MeasureTheory

structure PhaseLabel (L : Type) where
  pick : (Unit → ℂ) → L
  meas : ∀ l, MeasurableSet {w | pick w = l}

variable {L : Type}

def freq (k : PhaseLabel L) (l : L) : ℝ :=
  (directions Unit).real {w | k.pick w = l}

theorem label_cover : ∀ f : (Unit → ℂ) → L, (∀ l, MeasurableSet {w | f w = l}) →
    ∃ i : PhaseLabel L, i.pick = f :=
  fun f m => ⟨⟨f, m⟩, rfl⟩

theorem freq_nn (i : PhaseLabel L) (l : L) : 0 ≤ freq i l :=
  measureReal_nonneg

def pureLabel (l : L) : PhaseLabel L where
  pick := fun _ => l
  meas := by
    intro j
    by_cases e : l = j <;> simp [e]

variable [Fintype L]

theorem integral_freq (k : PhaseLabel L) (f : L → ℝ) :
    (∫ w, f (k.pick w) ∂directions Unit) = ∑ l, freq k l * f l := by
  classical
  let _ := directions_prob Unit
  let F (l : L) := Set.indicator {w | k.pick w = l} (fun _ => f l)
  have fi (l) : Integrable (F l) (directions Unit) :=
    (integrable_const (f l)).indicator (k.meas l)
  have eq : (fun w => f (k.pick w)) = (fun w => ∑ l, F l w) := by
    funext w
    rw [Finset.sum_eq_single_of_mem (k.pick w) (Finset.mem_univ _)]
    · exact (Set.indicator_of_mem (show w ∈ {v | k.pick v = k.pick w} from rfl)
        (fun _ => f (k.pick w))).symm
    · intro l _ ne
      exact Set.indicator_of_notMem (show w ∉ {v | k.pick v = l} from Ne.symm ne) (fun _ => f l)
  rw [eq, integral_finsetSum _ (fun l _ => fi l)]
  exact Finset.sum_congr rfl fun l _ => integral_indicator_const (f l) (k.meas l)

theorem freq_total (i : PhaseLabel L) : ∑ l, freq i l = 1 := by
  let _ := directions_prob Unit
  simpa only [integral_const, probReal_univ, one_smul, mul_one] using
    (integral_freq i (fun _ => 1)).symm

theorem freq_pure (l : L) (y : L → ℝ) :
    CircleLimits.slope (freq (pureLabel l)) y = y l := by
  let _ := directions_prob Unit
  rw [CircleLimits.slope, ← integral_freq]
  change (∫ _w, y l ∂directions Unit) = y l
  rw [integral_const, probReal_univ, one_smul]

end CircleRead

#print axioms CircleRead.PhaseLabel
#print axioms CircleRead.freq
#print axioms CircleRead.label_cover
#print axioms CircleRead.freq_nn
#print axioms CircleRead.pureLabel
#print axioms CircleRead.integral_freq
#print axioms CircleRead.freq_total
#print axioms CircleRead.freq_pure
