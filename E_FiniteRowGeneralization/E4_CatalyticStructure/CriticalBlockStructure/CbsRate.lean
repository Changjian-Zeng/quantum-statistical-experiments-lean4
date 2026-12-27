import CbsGen

namespace CriticalBlockStructure
open QuantumCommon CatalystCenterPetz
open scoped ENNReal

variable {F : ℕ → ℕ → Prop} {a b : ℕ}

/-- A positive length realizes the operational supremum exactly. -/
def Attained (F : ℕ → ℕ → Prop) : Prop :=
  ∃ n m : ℕ, 0 < n ∧ F n m ∧ asymptoticRateOf F = ENNReal.ofReal ((m:ℝ) / n)

theorem slope_le (hs : BlockStable F) (ha : 0 < a) (hf : F a b) :
    ENNReal.ofReal ((b:ℝ) / a) ≤ asymptoticRateOf F := by
  rw [rate_eq_blocks hs]
  exact le_sSup ⟨_, ⟨a,b,ha,hf,rfl⟩, rfl⟩

theorem no_free_row (hs : BlockStable F) (ht : asymptoticRateOf F ≠ ⊤) :
    ∀ m, F 0 m → m = 0 := by
  intro m hf
  by_contra hn
  obtain ⟨k,hk⟩ := exists_nat_gt (asymptoticRateOf F).toReal
  have hmk := hs.add (hs.empty 1) (repeat_block hs hf k)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hmk
  have h := (ENNReal.ofReal_le_iff_le_toReal ht).mp (slope_le hs Nat.one_pos hmk)
  rw [Nat.cast_one, div_one] at h
  exact hk.not_ge ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn))).trans h)

theorem some_positive (hs : BlockStable F) (hr : 0 < asymptoticRateOf F) :
    ∃ n m, F n m ∧ 0 < m := by
  by_contra hn
  apply hr.not_ge
  rw [rate_eq_blocks hs]
  apply sSup_le
  rintro _ ⟨_, ⟨n,m,_,hf,rfl⟩,rfl⟩
  have hz : m = 0 := Nat.eq_zero_of_not_pos (fun hp => hn ⟨n,m,hf,hp⟩)
  simp [hz]

theorem peak_rate (hs : BlockStable F) (hp : Peak F a b) :
    asymptoticRateOf F = ENNReal.ofReal ((b:ℝ) / a) := by
  refine le_antisymm ?_ (slope_le hs hp.1 hp.2.2.1)
  rw [rate_eq_blocks hs]
  apply sSup_le
  rintro _ ⟨_, ⟨n,m,hn,hf,rfl⟩, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have ha := hp.1
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm (m:ℝ)]
  exact_mod_cast hp.2.2.2 n m hf

theorem peak_of_rate (hs : BlockStable F) (hr : 0 < asymptoticRateOf F)
    (ha : 0 < a) (hf : F a b)
    (he : asymptoticRateOf F = ENNReal.ofReal ((b:ℝ) / a)) : Peak F a b := by
  have hb : 0 < b := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at he
    exact hr.ne' he
  refine ⟨ha,hb,hf,?_⟩
  intro n m hm
  rcases n.eq_zero_or_pos with h | h
  · subst n
    have ht : asymptoticRateOf F ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
    rw [no_free_row hs ht m hm]
    simp
  have hle := slope_le hs h hm
  rw [he, ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity), mul_comm (m:ℝ)] at hle
  exact_mod_cast hle

theorem attained_iff_peak (hs : BlockStable F) (hr : 0 < asymptoticRateOf F) :
    Attained F ↔ ∃ a b, Peak F a b := by
  constructor
  · rintro ⟨a,b,ha,hf,he⟩
    exact ⟨a,b,peak_of_rate hs hr ha hf he⟩
  · rintro ⟨a,b,hp⟩
    exact ⟨a,b,hp.1,hp.2.2.1,peak_rate hs hp⟩

theorem attained_iff_generated (hs : BlockStable F)
    (hr : 0 < asymptoticRateOf F) (ht : asymptoticRateOf F ≠ ⊤) :
    Attained F ↔ Generated F := by
  rw [attained_iff_peak hs hr]
  exact ⟨fun ⟨_,_,hp⟩ => peak_generated hs hp,
    fun hg => generated_peak hg (no_free_row hs ht) (some_positive hs hr)⟩

end CriticalBlockStructure
