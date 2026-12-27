import NxLimitCost
import NxLimitRate

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CatalystCenterPetz CentralTargetRates Filter
open scoped ENNReal Kronecker

variable {m n b a b₀ h c : ℕ} {r η C κ β ρ ε e d : ℝ}
    {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

theorem limit_choice (c : ℕ) (hr : 0 < r) (hη : 0 < η) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ β ρ ε : ℝ, 0 < β ∧ 0 < ρ ∧ 0 < ε ∧ ε < 1 ∧ 4*ε ≤ κ ∧
      ∀ h b₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {b a : ℕ} {e : ℝ}, 0 ≤ e → e ≤ ε →
        (b:ℝ) ≤ ρ*⌊r*n⌋₊ → (a:ℝ) ≤ C*((⌊r*n⌋₊:ℝ)*(2*e+2*ε)+1) →
        0 < b₀*(2*h)+n+b*c+⌈β*n⌉₊+a ∧
        ((b₀*(2*h)+n+b*c+⌈β*n⌉₊+a:ℕ):ℝ) ≤ (1+η)*n := by
  obtain ⟨β,ρ,ε,hβ,hρ,hε,he,hk,hρ',hu⟩ := limit_scales c hr hη hC hκ
  refine ⟨β,ρ,ε,hβ,hρ,hε,he,hk,fun h b₀ => ?_⟩
  filter_upwards [limit_eventual h b₀ c hη hC hβ hρ hε hρ' hu hr,
    eventually_gt_atTop 0] with n hn hn'
  intro b a e he₀ he₁ hb ha
  refine ⟨by omega,?_⟩
  rw [Nat.mul_comm b₀,Nat.add_comm _ n]
  exact hn he₀ he₁ (Nat.floor_le (by positivity)) hb ha

theorem limit_bound {x y : ℝ≥0∞} :
    x ≤ y ↔ ∀ r : ℝ, 0 < r → ENNReal.ofReal r < x → ENNReal.ofReal r ≤ y := by
  refine ⟨fun h _ _ hr => hr.le.trans h,fun h => ?_⟩
  by_contra! hlt
  obtain ⟨z,hz,hz'⟩ := exists_between hlt
  have hn := (hz'.trans_le le_top).ne
  have he := ENNReal.ofReal_toReal hn
  exact hz.not_ge (he.symm.trans_le
    (h z.toReal (ENNReal.toReal_pos (bot_le.trans_lt hz).ne' hn) (he.trans_lt hz')))

end NoncommutingTargetRates
