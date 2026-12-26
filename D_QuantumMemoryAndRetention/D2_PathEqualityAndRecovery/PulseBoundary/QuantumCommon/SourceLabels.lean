import QuantumCommon.EnergyWindow

/-! Distinct source blocks in an interval of real half-width at least one. -/
namespace QuantumCommon
open Real

variable {n m b : ℕ} {B Z w γ : ℝ}

theorem source_labels (hB : 1 ≤ B) (hZ : B ≤ Z) (hu : Z+B ≤ (n:ℝ)/2) :
    ∃ b : ℕ, 0 < b ∧ B/2 ≤ b ∧ (b:ℝ) ≤ B ∧
      ∃ u : Fin b ↪ Fin (n/2+1), ∀ i, |((u i).val:ℝ)-Z| ≤ B := by
  obtain ⟨hb,hb₁,hb₂⟩ := energy_count hB
  have hz := Nat.floor_le ((zero_le_one.trans hB).trans hZ)
  have hbound (i : Fin ⌊B⌋₊) : ((⌊Z⌋₊ + i.val : ℕ):ℝ) ≤ Z + B := by
    rw [Nat.cast_add]
    exact add_le_add hz ((Nat.cast_le.mpr i.isLt.le).trans hb₂)
  have hidx (i : Fin ⌊B⌋₊) : ⌊Z⌋₊ + i.val < n/2+1 := by
    have hh : 2*((⌊Z⌋₊+i.val:ℕ):ℝ) ≤ n := by linarith only [hbound i,hu]
    have hh' : 2*(⌊Z⌋₊+i.val) ≤ n := by exact_mod_cast hh
    omega
  let u : Fin ⌊B⌋₊ ↪ Fin (n/2+1) :=
    ⟨fun i => ⟨⌊Z⌋₊ + i.val,hidx i⟩, fun i j h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  refine ⟨_,hb,hb₁,hb₂,u,fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · change -B ≤ ((⌊Z⌋₊+i.val:ℕ):ℝ) - Z
    rw [Nat.cast_add]
    linarith only [hB,Nat.lt_floor_add_one Z,Nat.cast_nonneg (α := ℝ) i.val]
  · exact sub_le_iff_le_add.mpr ((hbound i).trans_eq (add_comm Z B))

theorem source_label_sum (γ : ℝ) (hm : m ≤ n) (hw : 0 ≤ w)
    (hb : √((n:ℝ)*w)/2 ≤ b) :
    4*exp (1/(4*γ))*√((m:ℝ)*w) ≤ 8*exp (1/(4*γ))*b := by
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm : (m:ℝ) ≤ n) hw)
  have h : √((m:ℝ)*w) ≤ 2*b := by linarith only [hs,hb]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (1/(4*γ))).le]

theorem source_spin_labels (hn : 0 < n) (hw : 1 ≤ w)
    (hZ : √((n:ℝ)*w) ≤ Z) (hu : Z+√((n:ℝ)*w) ≤ (n:ℝ)/2) :
    ∃ b : ℕ, 0 < b ∧ √((n:ℝ)*w)/2 ≤ b ∧ (b:ℝ) ≤ √((n:ℝ)*w) ∧
      ∃ u : Fin b ↪ Fin (n/2+1), ∀ i, |((u i).val:ℝ)-Z| ≤ √((n:ℝ)*w) := by
  have hp : 1 ≤ (n:ℝ)*w := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hw
  exact source_labels (by simpa using Real.sqrt_le_sqrt hp) hZ hu

end QuantumCommon
