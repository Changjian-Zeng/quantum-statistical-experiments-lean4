import QuantumSpectral.OrderDefs

/-! Strict lower bounds on either limiting exponent with finite thresholds. -/
namespace QuantumSpectral
open Filter

theorem level_iff (o : Bool) (d : ℝ) (f : ℕ → EReal) :
    (d : EReal) < level o f ↔ ∃ u > d, Occ o (fun n => (u : EReal) ≤ f n) := by
  constructor
  · intro h
    obtain ⟨u,du,uf⟩ := EReal.exists_between_coe_real h
    refine ⟨u,EReal.coe_lt_coe_iff.mp du,?_⟩
    cases o
    · change (u : EReal) < liminf f atTop at uf
      exact (eventually_lt_of_lt_liminf uf).mono fun _ hn => hn.le
    · change (u : EReal) < limsup f atTop at uf
      exact (frequently_lt_of_lt_limsup (h := uf)).mono fun _ hn => hn.le
  · rintro ⟨u,du,uf⟩
    refine (EReal.coe_lt_coe_iff.mpr du).trans_le ?_
    cases o
    · change (u : EReal) ≤ liminf f atTop
      exact le_liminf_of_le (h := uf)
    · change (u : EReal) ≤ limsup f atTop
      exact le_limsup_of_frequently_le' uf

theorem expo_iff {n : ℕ} (hn : 0 < n) (u z : ℝ) :
    (u : EReal) ≤ expo n z ↔ scale u n * z ≤ 1 := by
  by_cases hz : z ≤ 0
  · have bound : scale u n * z ≤ 1 :=
      (mul_nonpos_of_nonneg_of_nonpos (scale_pos _ _).le hz).trans zero_le_one
    simp [expo, hz, bound]
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have eq : scale u n * z = Real.exp ((n : ℝ) * u + Real.log z) := by
    rw [Real.exp_add, Real.exp_log (lt_of_not_ge hz), scale]
  simp only [expo, hz, ↓reduceIte, EReal.coe_le_coe_iff, le_div_iff₀ pos, eq,
    Real.exp_le_one_iff]
  constructor <;> intro h <;> linarith

end QuantumSpectral
