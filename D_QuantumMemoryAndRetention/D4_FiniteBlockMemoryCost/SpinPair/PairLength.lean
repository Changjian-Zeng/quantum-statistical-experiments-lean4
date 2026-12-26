import PairLayout
import PairJoin

noncomputable section
namespace SpinPair
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped SpinLattice GroupScales Filter
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1900000

variable {p q κ ε β C α δ B W A L : ℝ} {n : ℕ}

theorem length_cost (hp : 0 < p) (hp' : p < 1/2)
    (ha : 0 < α) (hb : 0 < β) (hl : 0 < L) (hx : 1 ≤ cubeSide n)
    (hn : endpoint A n ≤ n)
    (hc : β*α + W + spinSlope p*(B+1) + L ≤ A*L) :
    exp (-(n:ℝ)*L + spinSlope p*(B*cubeSide n+1)) ≤
      exp (-β*(endpoint α n:ℝ)) *
        exp (-((n-endpoint A n:ℕ):ℝ)*L-W*cubeSide n) := by
  have d : (endpoint α n:ℝ) ≤ α*cubeSide n := Nat.floor_le (mul_nonneg ha.le (side_pos n))
  have e : A*cubeSide n < (endpoint A n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [← exp_add,exp_le_exp,Nat.cast_sub hn]
  linarith only [mul_le_mul_of_nonneg_left d hb.le,mul_lt_mul_of_pos_right e hl,
    mul_le_mul_of_nonneg_right hc (side_pos n),le_mul_of_one_le_right hl.le hx,
    le_mul_of_one_le_right (spin_slope_pos hp hp').le hx]

theorem lengths (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (ha : 0 < α) (hb : 0 < β) (hl : 0 < L) (W B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      let l := n-endpoint A n
      let μ := exp (-(l:ℝ)*L-W*cubeSide n)
      n ≤ 2*l ∧ l ≤ n-endpoint α n ∧
      exp (-(n:ℝ)*L + spinSlope p*(B*cubeSide n+1)) ≤ exp (-β*(endpoint α n:ℝ))*μ ∧
      exp (-(n:ℝ)*L + spinSlope q*(B*cubeSide n+1)) ≤ exp (-β*(endpoint α n:ℝ))*μ := by
  let e := fun x => β*α + W + spinSlope x*(B+1) + L
  let A := max α (max (e p / L) (e q / L))
  have h : α ≤ A := le_max_left _ _
  have hA := ha.trans_le h
  refine ⟨A,hA,?_⟩
  filter_upwards [short_scale (by positivity : 0 < 2*A),
    eventually_ready hA hl one_pos,eventually_ready one_pos hl one_pos] with n h₁ h₂ h₃
  have hx : 1 ≤ cubeSide n := by
    have := h₃.2.1
    rw [one_mul] at this
    exact (by norm_num : (1:ℝ) ≤ 2).trans this
  have d : endpoint α n ≤ endpoint A n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (side_pos n))
  exact ⟨half_endpoint hA h₁,Nat.sub_le_sub_left d n,
    length_cost hp hp' ha hb hl hx h₂.1.le
      ((div_le_iff₀ hl).mp ((le_max_left (e p/L) (e q/L)).trans (le_max_right _ _))),
    length_cost hq hq' ha hb hl hx h₂.1.le
      ((div_le_iff₀ hl).mp ((le_max_right (e p/L) (e q/L)).trans (le_max_right _ _)))⟩

theorem fixed_profiles (hk : 0 < κ) (he : 0 < ε) (ha : 0 < α) (hb : 0 < β)
    (hC : 0 ≤ C) (hl : 0 < L) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ᶠ n : ℕ in atTop,
      let d := (endpoint α n:ℝ)
      let m := n-endpoint α n
      0 < m ∧ d = ((n-m:ℕ):ℝ) ∧ exp (-(n:ℝ)*L) ≤ 1/2 ∧
      slack n d β C 6 ≤ δ ∧ 8*δ ≤ gapFactor κ * min 1 (d/cubeSide n) ∧
      Profile n ⌊ε*d⌋₊ κ d δ (total κ ε α) (scaleRoot κ ε α δ) (B*cubeSide n) := by
  let δ := gapFactor κ * min 1 (α/2) / 8
  obtain ⟨gp,gu⟩ := gap_factor_bounds hk
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1/8 := by
    unfold δ
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right gp.le (min_le_left _ _)).trans gu) (by norm_num)
  refine ⟨δ,front κ ε α δ,dp,du,?_⟩
  filter_upwards [eventually_ready ha hl (scale_start_pos κ ε β C 6 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ))] with n f u
  let d := (endpoint α n:ℝ)
  have hn : 0 < n := Nat.zero_lt_of_lt f.1
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have cp : 0 < cubeSide n := by unfold cubeSide; positivity
  have h₂ : 2 ≤ α*cubeSide n := f.2.1
  have e : α*cubeSide n < d+1 := Nat.lt_floor_add_one _
  have h₃ : α/2*cubeSide n ≤ d := by linarith
  obtain ⟨pp,lo,_⟩ := scale_rounding h₁ he f.2.2.1
  refine ⟨Nat.sub_pos_of_lt f.1,by rw [Nat.sub_sub_self f.1.le],f.2.2.2,?_,?_,
    profile_of hk he ha dp (by linarith) hn pp lo h₃ (endpoint_estimate ha h₂)⟩
  · have small := (scale_absorption h₁ hk he hb hC zero_le_one f.2.2.1).2.1
    rw [rpow_neg (by positivity),rpow_one,← one_div] at small
    exact small.trans ((div_le_iff₀ (by positivity)).mpr
      (by linarith [(div_le_iff₀ dp).mp u]))
  · have h := mul_le_mul_of_nonneg_left (min_le_min_left (1:ℝ) ((le_div_iff₀ cp).mpr h₃)) gp.le
    exact le_trans (le_of_eq (by unfold δ; ring)) h

end SpinPair
