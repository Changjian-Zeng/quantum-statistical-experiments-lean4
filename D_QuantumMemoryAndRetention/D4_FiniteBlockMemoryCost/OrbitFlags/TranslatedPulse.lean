import PulseData

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
variable {h d : ℕ} {X : Fin h → Space d} {a : Fin h}

theorem translated_site (X : Fin h → Space d) (a j : Fin h) (c u : ℝ) :
    (turn (anchor (X a)) c)ᴴ * siteVector X a j (fun _ => 1) u *
      turn (anchor (X a)) c = siteVector X a j (fun _ => 1) (c + u) := by
  simp only [siteVector, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [add_comm c u, turn_add, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def shiftPulse (Q : PulseData X a) (c : ℝ) : PulseData X a where
  K := (fun u : ℝ => c + u) '' Q.K
  Z x := (turn (anchor (X a)) c)ᴴ * Q.Z (x - c) * turn (anchor (X a)) c
  compact := Q.compact.image (continuous_const.add continuous_id)
  measurable := (measurable_const.mul (Q.measurable.comp
    (show Measurable (fun x : ℝ => x - c) by fun_prop))).mul measurable_const
  bounded := by
    let U := turn (anchor (X a)) c
    obtain ⟨B, hB⟩ := Q.bounded
    refine ⟨‖Uᴴ‖ * B * ‖U‖, ?_⟩
    intro x
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  outside := by
    intro x hx
    have he : x - c ∉ Q.K := fun hu => hx ⟨x - c, hu, by dsimp; ring⟩
    rw [Q.outside _ he, Matrix.mul_zero, Matrix.zero_mul]
  legal := by
    intro x
    obtain ⟨j, s, hs, he⟩ := Q.legal (x - c)
    refine ⟨j, s, hs, ?_⟩
    rw [he, Matrix.mul_smul, Matrix.smul_mul, translated_site, add_sub_cancel]

theorem shiftPulse_K (Q : PulseData X a) (c : ℝ) :
    (shiftPulse Q c).K = (fun u : ℝ => c + u) '' Q.K := rfl

theorem shiftPulse_Z (Q : PulseData X a) (c u : ℝ) :
    (shiftPulse Q c).Z (c + u) = (turn (anchor (X a)) c)ᴴ * Q.Z u * turn (anchor (X a)) c := by
  change (turn (anchor (X a)) c)ᴴ * Q.Z (c + u - c) * turn (anchor (X a)) c = _
  rw [add_sub_cancel_left]

theorem shift_disjoint (P Q : PulseData X a) :
    ∀ᶠ c : ℝ in atTop, Disjoint P.K (shiftPulse Q c).K := by
  obtain ⟨A, hA⟩ := P.compact.bddAbove
  obtain ⟨B, hB⟩ := Q.compact.bddBelow
  filter_upwards [eventually_gt_atTop (A - B)] with c hc
  apply Set.disjoint_left.mpr
  intro x hx hu
  rw [shiftPulse_K] at hu
  obtain ⟨u, h, rfl⟩ := hu
  have h₁ : c + u ≤ A := hA hx
  have h₂ : B ≤ u := hB h
  linarith

theorem shift_off (Q : PulseData X a) (x : ℝ) :
    ∀ᶠ c : ℝ in atTop, x ∉ (shiftPulse Q c).K := by
  obtain ⟨B, hB⟩ := Q.compact.bddBelow
  filter_upwards [eventually_gt_atTop (x - B)] with c hc
  rw [shiftPulse_K]
  rintro ⟨u, h, he⟩
  change c + u = x at he
  have hu : B ≤ u := hB h
  linarith

def appendShift (P Q : PulseData X a) (c : ℝ) : PulseData X a := by
  classical
  let R := shiftPulse Q c
  exact if hd : Disjoint P.K R.K then
    P.append R.K R.Z R.compact hd R.measurable R.bounded R.outside R.legal else P

theorem appendShift_K (P Q : PulseData X a) {c : ℝ} (hd : Disjoint P.K (shiftPulse Q c).K) :
    (appendShift P Q c).K = P.K ∪ (shiftPulse Q c).K := by
  unfold appendShift
  dsimp only
  rw [dite_eq_left hd]
  rfl

theorem appendShift_Z (P Q : PulseData X a) {c : ℝ} (hd : Disjoint P.K (shiftPulse Q c).K) :
    (appendShift P Q c).Z = P.Z + (shiftPulse Q c).Z := by
  unfold appendShift
  dsimp only
  rw [dite_eq_left hd]
  rfl

theorem appendShift_overlap (P Q : PulseData X a) {c : ℝ}
    (hd : ¬Disjoint P.K (shiftPulse Q c).K) : appendShift P Q c = P := by
  unfold appendShift
  dsimp only
  rw [dite_eq_right hd]

end LieMemory
