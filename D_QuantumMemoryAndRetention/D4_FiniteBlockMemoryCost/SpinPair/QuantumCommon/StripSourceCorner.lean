import QuantumCommon.StripSourceOffset
import QuantumCommon.StripTargetFloor

noncomputable section
namespace QuantumCommon
open Real

variable {p q x y η c s z : ℝ}

theorem strip_corner_change (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y X Y : ℝ,
      (x,y) ∈ phaseRegion c s η → 0 < phaseDeficit c s x y →
      (X,Y) ∈ phaseRegion c s η → 0 < phaseDeficit c s X Y →
      phaseRate c s x y - phaseRate c s X Y ≤ C*(|x-X|+|y-Y|) := by
  obtain ⟨l,C,hl,hC,hmove⟩ := phase_shift_uniform hc hs hu hη
  refine ⟨C,hC,?_⟩
  intro x y X Y hxy hd hXY hD
  have he := le_min hxy.1.1.1.1 hXY.1.1.1.1
  have hf := le_min hxy.1.1.2.1 hXY.1.1.2.1
  have h₀ := (hmove _ _ _ _ hxy hd ⟨he,min_le_left _ _⟩ ⟨hf,min_le_left _ _⟩).1
  have h₁ := (hmove _ _ _ _ hXY hD ⟨he,min_le_right _ _⟩ ⟨hf,min_le_right _ _⟩).2
  have h₂ := phase_rectangle hc hs hXY ⟨he,min_le_right _ _⟩ ⟨hf,min_le_right _ _⟩
  have h₃ : √(phaseDeficit c s (min x X) (min y Y)) ≤ 1 :=
    sqrt_le_iff.mpr ⟨zero_le_one,by simpa using phase_deficit_one hc hs hu hη h₂⟩
  have h₄ : phaseRate c s x y ≤ phaseRate c s (min x X) (min y Y) :=
    sub_nonneg.mp ((mul_nonneg (by positivity)
      (add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _)))).trans h₀)
  have hm (a b : ℝ) : b-min a b ≤ |a-b| := by
    rcases le_total a b with ht|ht
    · rw [min_eq_left ht,abs_sub_comm]
      exact le_abs_self _
    · rw [min_eq_right ht,sub_self]
      exact abs_nonneg _
  exact (sub_le_sub_right h₄ _).trans (h₁.trans (mul_le_mul
    (mul_le_of_le_one_right hC.le h₃) (add_le_add (hm x X) (hm y Y))
    (add_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr (min_le_right _ _))) hC.le))

private theorem strip_floor_move {x t h E : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc (2*η) (1-2*η)) (he : |h*x-t| ≤ E) (hl : E+1 ≤ η*h) :
    0 ≤ t ∧ (⌊t⌋₊:ℝ)/h ∈ Set.Icc η (1-η) ∧ h*|x-(⌊t⌋₊:ℝ)/h| ≤ E+1 := by
  have hu := mul_le_mul_of_nonneg_left hx.1 hh.le
  have hv := mul_le_mul_of_nonneg_left hx.2 hh.le
  obtain ⟨h₀,h₁⟩ := abs_le.mp he
  have ht : 0 ≤ t := by linarith only [hl,h₁,hu,(abs_nonneg _).trans he]
  have hs := Nat.floor_le ht
  have hf := Nat.lt_floor_add_one t
  refine ⟨ht,⟨(le_div_iff₀ hh).mpr ?_,(div_le_iff₀ hh).mpr ?_⟩,?_⟩
  · linarith only [hu,h₁,hf,hl]
  · linarith only [hv,h₀,hs,hl]
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh,mul_sub,mul_div_cancel₀ _ hh.ne']
  exact abs_le.mpr ⟨by linarith only [hs,h₀],by linarith only [hf,h₁]⟩

def stripRound (p δ : ℝ) := |sourceOffset δ|/spinSlope p + 1

theorem strip_round_pos {δ : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    0 < stripRound p δ := by
  have hs := spin_slope_pos hp hp'
  unfold stripRound
  positivity

theorem strip_corner_axis {m : ℕ} (j : Fin (m/2+1)) {δ t : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hm : 0 < m) (hh : 0 < m-2*j.val)
    (hδ : 0 < δ) (hl : δ ≤ (j.val:ℝ)/m) (hr : (j.val:ℝ)/m ≤ 1/2-δ)
    (hx : arcCut p (j.val/m) (t/m) ∈ Set.Icc (2*η) (1-2*η))
    (hk : stripRound p δ ≤ η*(m-2*j.val:ℕ)) :
    let h := m-2*j.val
    let i := targetReach p m j t
    0 ≤ i ∧ (⌊i⌋₊:ℝ)/h ∈ Set.Icc η (1-η) ∧
      (h:ℝ)*|arcCut p (j.val/m) (t/m)-(⌊i⌋₊:ℝ)/h| ≤ stripRound p δ := by
  have hs := spin_slope_pos hp hp'
  have h₁ : (0:ℝ) < m := by positivity
  have h₂ : (0:ℝ) < (m-2*j.val:ℕ) := by positivity
  have ht : ((m-2*j.val:ℕ):ℝ)*arcCut p (j.val/m) (t/m) =
      (t-sourceBase p m j.val)/spinSlope p := by
    have h₃ : (1:ℝ)-2*(j.val/m) = ((m-2*j.val:ℕ):ℝ)/m := by
      rw [Nat.cast_sub (by omega : 2*j.val ≤ m),Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    rw [arcCut,h₃,sourceBase]
    field_simp
  apply strip_floor_move h₂ hx _ hk
  rw [ht,targetReach,← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right ((source_energy_offset j hp hp' hm hδ hl hr).trans
    (le_abs_self _)) hs.le

end QuantumCommon
