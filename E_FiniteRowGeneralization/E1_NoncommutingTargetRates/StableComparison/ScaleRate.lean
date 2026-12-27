import ScaleRestriction
import PacketMixture

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon RowCompare
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000
variable {L : Type} {X Y : States L}

open scoped ENNReal

def rate (X Y : States L) : ℝ≥0∞ :=
  CatalystCenterPetz.asymptoticRateOf (plainBlocks X.val.val.val Y.val.val.val)

def tested (X : States L) := {f : States L → ℝ // Stable X f ∧
  (PeakRule f ∨ AffineRule f ∨ ∃ c : ℝ, c ≠ 0 ∧ AffineRule (fun A => Real.exp (c * f A)))}

theorem rate_blocks (X Y : States L) :
    rate X Y = sSup (ENNReal.ofReal '' ratios X Y) :=
  rate_eq_blocks (plain_stable _ _ X.property Y.property)

theorem rate_upper {r : ℝ} (hr : 0 ≤ r) :
    rate X Y ≤ ENNReal.ofReal r ↔ r ∈ upperBounds (ratios X Y) := by
  rw [rate_blocks]
  constructor
  · intro h u hu
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp
      (le_trans (le_sSup (Set.mem_image_of_mem ENNReal.ofReal hu)) h)
  · intro h
    apply sSup_le
    rintro _ ⟨u,hu,rfl⟩
    exact ENNReal.ofReal_le_ofReal (h hu)

theorem Stable.rate_bound {f : States L → ℝ} (hf : Stable X f) (Y : States L) :
    rate X Y ≤ (ENNReal.ofReal (f Y))⁻¹ := by
  rcases (hf.pos Y).eq_or_lt with e|p
  · simp [← e]
  rw [← ENNReal.ofReal_inv_of_pos p,rate_upper (inv_nonneg.mpr p.le)]
  exact hf.upper (by rw [inv_mul_cancel₀ p.ne'])

theorem incompatible_rate (h : ¬ Respects X Y) : rate X Y = 0 := by
  apply le_antisymm _ bot_le
  change rate X Y ≤ 0
  rw [← ENNReal.ofReal_zero,rate_upper le_rfl]
  rintro _ ⟨n,m,_,q,rfl⟩
  have hm : m = 0 := Nat.eq_zero_of_not_pos (fun p => h (respect_of_block p q))
  simp [hm]

variable [Fintype L]

theorem finite_rate_minimum (h : Respects X Y) (fin : rate X Y ≠ ⊤) :
    ∃ f : tested X, 0 < f.val Y ∧ rate X Y = (ENNReal.ofReal (f.val Y))⁻¹ := by
  let r := (rate X Y).toReal
  have ub : r ∈ upperBounds (ratios X Y) :=
    (rate_upper ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal fin).symm.le
  obtain ⟨f,hf,g⟩ := (upper_iff_finite h).mp ub
  have pos : 0 < f Y := (hf.pos Y).lt_of_ne (by
    intro e
    rw [← e,mul_zero] at g
    exact one_pos.not_ge g)
  refine ⟨⟨f,hf,trichotomy hf⟩,pos,le_antisymm (hf.rate_bound Y) ?_⟩
  change (ENNReal.ofReal (f Y))⁻¹ ≤ rate X Y
  rw [← ENNReal.ofReal_inv_of_pos pos,ENNReal.ofReal_le_iff_le_toReal fin,← one_div]
  exact (div_le_iff₀ pos).mpr g

theorem rate_formula (h : Respects X Y) :
    rate X Y = ⨅ f : tested X, (ENNReal.ofReal (f.val Y))⁻¹ := by
  refine le_antisymm (le_iInf fun f => f.property.1.rate_bound Y) ?_
  by_cases fin : rate X Y = ⊤
  · rw [fin]
    exact le_top
  obtain ⟨f,_,e⟩ := finite_rate_minimum h fin
  rw [e]
  exact iInf_le _ f

theorem finite_threshold (h : Respects X Y) :
    AtLeastOne X.val.val.val Y.val.val.val ↔ ∀ f : tested X, f.val Y ≤ 1 := by
  constructor
  · intro p f
    by_contra! le
    have pos := zero_lt_one.trans le
    have b := f.property.1.upper (Y := Y) (r := 1/f.val Y) (by rw [div_mul_cancel₀ _ pos.ne'])
    exact ((div_lt_one pos).mpr le).not_ge (p _ b)
  · intro p u hu
    obtain ⟨f,hf,g⟩ := (upper_iff_finite h).mp hu
    have t : 0 ≤ u := by
      have z := (plain_stable _ _ X.property Y.property).empty 1
      exact hu ⟨1,0,one_pos,z,by simp⟩
    exact g.trans (mul_le_of_le_one_right t (p ⟨f,hf,trichotomy hf⟩))

theorem finite_strict (h : Respects X Y) :
    StrictGain X.val.val.val Y.val.val.val ↔ ∀ f : tested X, f.val Y < 1 := by
  constructor
  · rintro ⟨n,m,hn,hm,q⟩ f
    have pm : 0 < m := hn.trans hm
    have g := f.property.1.block (Y := Y) q
    by_contra! le
    have k : (n:ℝ) < m := by exact_mod_cast hm
    exact k.not_ge (le_trans (le_mul_of_one_le_right (by positivity) le) g)
  · intro p
    by_contra g
    have ub : (1:ℝ) ∈ upperBounds (ratios X Y) := by
      rintro v ⟨n,m,hn,b,rfl⟩
      rw [div_le_one (by exact_mod_cast hn : (0:ℝ) < n)]
      exact_mod_cast (le_of_not_gt fun r => g ⟨n,m,hn,r,b⟩ : m ≤ n)
    obtain ⟨f,hf,u⟩ := (upper_iff_finite h).mp ub
    rw [one_mul] at u
    exact (p ⟨f,hf,trichotomy hf⟩).not_ge u

end PacketSystems
