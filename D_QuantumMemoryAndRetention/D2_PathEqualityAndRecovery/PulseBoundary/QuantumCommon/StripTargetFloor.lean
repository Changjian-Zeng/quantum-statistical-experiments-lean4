import QuantumCommon.StripTargetCore

noncomputable section
namespace QuantumCommon
open Real

def stripTargetCost (m : ℕ) (p q x y t v : ℝ) (j : Fin (m/2+1)) : ℝ :=
  let h := m-2*j.val
  let i := ⌊targetReach p m j t⌋₊
  let k := ⌊targetReach q m j v⌋₊
  (h:ℝ) * phaseRate x y ((i:ℝ)/h) ((k:ℝ)/h)

def stripTargetInner (m : ℕ) (p q t v η : ℝ) (j : Fin (m/2+1)) : Prop :=
  let h := m-2*j.val
  let i := ⌊targetReach p m j t⌋₊
  let k := ⌊targetReach q m j v⌋₊
  0 ≤ targetReach p m j t → 0 ≤ targetReach q m j v →
    η*m ≤ h ∧ (i:ℝ)/h ∈ Set.Icc η (1-η) ∧ (k:ℝ)/h ∈ Set.Icc η (1-η)

theorem strip_target_floor {x y η a b g : ℝ} {h : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hη : 0 < η) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 < g) (hgap : targetGapReal x y h a b g) :
    let u := (⌊a⌋₊:ℝ)/h
    let v := (⌊b⌋₊:ℝ)/h
    u ∈ Set.Icc η (1-η) → v ∈ Set.Icc η (1-η) →
    (u,v) ∈ phaseRegion x y η ∧ g ≤ √(phaseDeficit x y u v) ∧
      0 < phaseDeficit x y u v := by
  intro u v hu hv
  have ht : 0 < (h:ℝ) := by positivity
  have hi : ⌊a⌋₊ < h := by
    have h' := (div_lt_one ht).mp (hu.2.trans_lt (by linarith : 1-η < 1))
    exact_mod_cast h'
  have h₁ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le ha)) hx.le
  have h₂ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (sub_le_sub_left (Nat.floor_le ha) (h:ℝ))) hy.le
  have hm := h₁.trans (hgap.1.trans h₂)
  have hd := hgap.2.trans (sub_le_sub (pow_le_pow_left₀ (sub_nonneg.mpr hgap.1)
    (sub_le_sub h₂ h₁) 2) (Nat.floor_le hb))
  have hu' : (h:ℝ) * u = ⌊a⌋₊ := mul_div_cancel₀ _ ht.ne'
  have hv' : (h:ℝ) * v = ⌊b⌋₊ := mul_div_cancel₀ _ ht.ne'
  have hp := (phase_rescale (c:=x) (s:=y) hh hi hu' hv').1
  have hd' : g^2 ≤ phaseDeficit x y u v :=
    (mul_le_mul_iff_right₀ ht).mp (hd.trans_eq hp)
  have he : x * √u ≤ y * √(1-u) := by
    rw [← hu', ← show (h:ℝ)*(1-u) = h-h*u by ring, Real.sqrt_mul ht.le,
      Real.sqrt_mul ht.le, mul_left_comm x, mul_left_comm y] at hm
    exact (mul_le_mul_iff_right₀ (sqrt_pos.mpr ht)).mp hm
  have hpos := (sq_pos_of_pos hg).trans_le hd'
  exact ⟨⟨⟨⟨hu,hv⟩,he⟩,hpos.le⟩, (le_sqrt hg.le hpos.le).mpr hd',hpos⟩

end QuantumCommon
