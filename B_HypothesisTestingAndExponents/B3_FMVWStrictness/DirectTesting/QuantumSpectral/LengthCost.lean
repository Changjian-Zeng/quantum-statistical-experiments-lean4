import QuantumSpectral.LengthReader
import QuantumSpectral.MetricGap
import QuantumSpectral.LinearPeak

/-! One and the same alternative witnesses the full trace distance estimate. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

theorem length_overlap {X Y : Space m} (ha : A ∈ flatStates m) (hb : B ∈ flatStates m)
    (hx : X * Xᴴ = A) (hy : Y * Yᴴ ≤ B) :
    (traceLength A B / 2)^2 + ‖(Xᴴ * Y).trace‖^2 ≤ 1 := by
  obtain ⟨P,hp,hq,_,e⟩ := traceLength_reader ha hb
  rw [← e]
  exact metric_gap ha hb hx hy (Matrix.nonneg_iff_posSemidef.mp hp) (Matrix.le_iff.mp hq)

theorem length_witness (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (he : 0 < strongRate {A} T r) :
    ∃ B ∈ T, (traceLength A B / 2)^2 + Real.exp (strongRate {A} T r - r) ≤ 1 := by
  obtain ⟨X,hx⟩ := gram_root ha.1
  obtain ⟨Z,hz,Y,hy,u⟩ := linear_peak hx ha ht ct he
  refine ⟨Z,hz,?_⟩
  apply le_trans _ (length_overlap ha (ht.2 Z hz) hx hy)
  apply add_le_add le_rfl
  have q := pow_le_pow_left₀ (Real.exp_pos _).le u 2
  rwa [pow_two,← Real.exp_add,add_halves] at q

/-- Capped negative logarithm. Defined even at or below zero. -/
def cappedLog (r s : ℝ) := - Real.log (max (Real.exp (-r)) s)

theorem cappedLog_zero (r : ℝ) : cappedLog r 0 = r := by
  rw [cappedLog,max_eq_left (Real.exp_pos _).le,Real.log_exp,neg_neg]

theorem cappedLog_eq (r : ℝ) {s : ℝ} (hs : 0 < s) :
    cappedLog r s = min r (-Real.log s) := by
  unfold cappedLog
  rcases le_total (Real.exp (-r)) s with l|l
  · rw [max_eq_right l,min_eq_right]
    exact neg_le.mpr ((Real.le_log_iff_exp_le hs).mpr l)
  · rw [max_eq_left l,Real.log_exp,neg_neg,min_eq_left]
    exact le_neg.mpr ((Real.log_le_iff_le_exp hs).mpr l)

theorem cappedLog_anti (r : ℝ) {u v : ℝ} (h : u ≤ v) : cappedLog r v ≤ cappedLog r u :=
  neg_le_neg (Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le_max le_rfl h))

theorem cappedLog_linear (r s : ℝ) : min r s ≤ cappedLog r (1-s) := by
  by_cases h : 0 < 1-s
  · rw [cappedLog_eq r h]
    apply min_le_min le_rfl
    linarith [Real.log_le_sub_one_of_pos h]
  · rw [cappedLog,max_eq_left ((le_of_not_gt h).trans (Real.exp_pos _).le),Real.log_exp,neg_neg]
    exact min_le_left _ _

theorem length_charge (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hd : 0 ≤ d) (lo : ∀ B ∈ T, d ≤ traceLength A B) (r : ℝ) :
    min r (d^2/4) ≤ cappedLog r (1-d^2/4) ∧
    cappedLog r (1-d^2/4) ≤ r - strongRate {A} T r := by
  refine ⟨cappedLog_linear _ _,?_⟩
  rw [cappedLog,neg_le,neg_sub,Real.le_log_iff_exp_le (lt_max_of_lt_left (Real.exp_pos _))]
  by_cases hp : 0 < strongRate {A} T r
  · obtain ⟨Z,hz,v⟩ := length_witness ha ht ct hp
    apply le_max_of_le_right
    linarith [pow_le_pow_left₀ hd (lo Z hz) 2]
  · apply le_max_of_le_left
    exact Real.exp_le_exp.mpr (by linarith)

end QuantumSpectral
