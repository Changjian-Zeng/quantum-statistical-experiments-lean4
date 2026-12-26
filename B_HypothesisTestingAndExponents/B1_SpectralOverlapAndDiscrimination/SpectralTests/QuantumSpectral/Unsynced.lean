import QuantumSpectral.PairCuts
import QuantumSpectral.Alternating

/-! Complementary subsequences of perfect tests for two label pairs.
All the states are diagonal in the same fixed two-dimensional basis. -/
noncomputable section
namespace QuantumSpectral
open Matrix Filter Alternating
open scoped MatrixOrder ComplexOrder

namespace Unsynced

def X (_ : ℕ) (_ : Unit) : M := first
def Y (n : ℕ) (j : Fin 2) : M := second (n+j.val)

theorem normalized (n : ℕ) :
    (∀ i, (X n i).PosSemidef ∧ (X n i).trace = 1) ∧
    (∀ j, (Y n j).PosSemidef ∧ (Y n j).trace = 1) :=
  ⟨fun _ => ⟨(states n).1, (states n).2.1⟩, fun j => (states (n+j.val)).2.2⟩

theorem commuting (n : ℕ) :
    (∀ i j, X n i * X n j = X n j * X n i) ∧
    (∀ i j, Y n i * Y n j = Y n j * Y n i) ∧
    (∀ i j, X n i * Y n j = Y n j * X n i) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro i j
    unfold Y second
    split_ifs <;> simp [Matrix.mul_sub, Matrix.sub_mul]
  · intro i j
    unfold X Y second
    split <;> simp [Matrix.mul_sub, Matrix.sub_mul]

private theorem square : first * first = first := by
  rw [first, diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem separate (i : Unit) (j : Fin 2) (d r : ℝ) :
    Attains (D := fun _ => 2) true d r (fun n => X n i) (fun n => Y n j) := by
  refine ⟨fun n => cut (n+j.val), fun n => cut_effect _, d+1, by linarith,
    r+1, by linarith, ?_, ?_⟩
  · change ∃ᶠ n in atTop, scale (d+1) n * (X n i * (1-cut (n+j.val))).trace.re ≤ 1
    refine frequently_atTop.2 fun N => ⟨2*N+j.val, by omega, ?_⟩
    have hn : (2*N+j.val+j.val) % 2 = 0 := by omega
    simp [X, cut, hn, Matrix.mul_sub, square]
  · refine Eventually.of_forall fun n => ?_
    by_cases hn : (n+j.val) % 2 = 0
    · simp [Y, second, cut, hn, Matrix.sub_mul, square]
    · simp [cut, hn]

private theorem coincides (n : ℕ) : ∃ j : Fin 2, Y n j = X n () := by
  by_cases hn : n % 2 = 0
  · refine ⟨1, ?_⟩
    have h : (n+1) % 2 ≠ 0 := by omega
    simp [Y, X, second, h]
  · exact ⟨0, by simp [X, Y, second, hn]⟩

private theorem small {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, ∀ z : ℝ, scale u n * z ≤ 1 → 4*z ≤ 1 := by
  filter_upwards [absorb hu 4] with n hn
  intro z hz
  have h := hn (4*z) (by rw [mul_left_comm]; linarith)
  simpa [scale] using h

theorem impossible (r : ℝ) (hr : 0 ≤ r) :
    ¬ possible (D := fun _ => 2) X Y true 0 r := by
  rintro ⟨T, _, u, hu, v, hv, left, right⟩
  have often : ∃ᶠ n in atTop, ∀ i, scale u n * (X n i * (1 - T n)).trace.re ≤ 1 := left
  obtain ⟨n, ha, hb, su, sv⟩ :=
    (often.and_eventually (right.and ((small hu).and (small (hr.trans_lt hv))))).exists
  obtain ⟨j, eq⟩ := coincides n
  have h := su _ (ha ())
  have k : 4 * (Y n j * T n).trace.re ≤ 1 := sv _ (hb j)
  rw [eq] at k
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re,
    ((normalized n).1 ()).2, Complex.one_re] at h
  linarith

theorem common_zero (r : ℝ) (hr : 0 ≤ r) :
    direct (D := fun _ => 2) X Y true r = 0 := by
  apply le_antisymm
  · apply le_of_not_gt
    rw [← EReal.coe_zero, direct_lt]
    exact impossible r hr
  · refine cut_le fun d hd => ?_
    rw [direct_lt]
    have hd' : d < 0 := by simpa using hd
    refine ⟨fun _ => 0, fun _ => ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩,
      0, hd', r+1, by linarith, ?_, ?_⟩
    · apply Filter.Eventually.frequently
      exact Eventually.of_forall fun n i => by simp [scale, ((normalized n).1 i).2]
    · exact Eventually.of_forall fun n j => by simp

theorem separate_top (r : ℝ) :
    (⨅ i, ⨅ j, pairRate (D := fun _ => 2) (fun n => X n i) (fun n => Y n j) true r) = ⊤ := by
  refine top_unique (le_iInf fun i => le_iInf fun j => cut_le fun d _ => ?_)
  rw [pair_lt]
  exact separate i j d r

end Unsynced

open Unsynced

/-- The gap remains maximal even for commuting, normalized states. -/
theorem unsynced_counterexample (r : ℝ) (hr : 0 ≤ r) :
    direct (D := fun _ => 2) X Y true r = 0 ∧
    (⨅ i, ⨅ j, pairRate (D := fun _ => 2) (fun n => X n i) (fun n => Y n j) true r) = ⊤ ∧
    direct (D := fun _ => 2) X Y true r <
      ⨅ i, ⨅ j, pairRate (D := fun _ => 2) (fun n => X n i) (fun n => Y n j) true r := by
  refine ⟨common_zero r hr, separate_top r, ?_⟩
  rw [common_zero r hr, separate_top]
  exact EReal.zero_lt_top

end QuantumSpectral
