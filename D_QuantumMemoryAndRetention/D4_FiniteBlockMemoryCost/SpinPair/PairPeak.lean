import PairPacket
noncomputable section
namespace SpinPair
open Matrix Real Finset SpinGrouped SpinLattice QuantumCommon PairedTransfer Filter
set_option maxHeartbeats 2100000

def cubeSide (n : ℕ) := (n:ℝ)^((1:ℝ)/3)
variable {n m W : ℕ} {r u v p q c s ℓ a b L R C ε : ℝ}

theorem side_pos (n : ℕ) : 0 ≤ cubeSide n := by unfold cubeSide; positivity

theorem short_scale (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, C * cubeSide n < n := by
  filter_upwards [eventually_ready hC one_pos one_pos] with n h
  exact (Nat.floor_lt (mul_nonneg hC.le (side_pos n))).mp h.1

theorem band_weight (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r) (hr' : r < 1/2)
    (hm : 0 < m) (hmn : m ≤ n) (hz : 1 ≤ r/2*m)
    (hs : 1 ≤ cubeSide n) (hw : (W:ℝ) ≤ cubeSide n) (hl : log ((n:ℝ)+1) ≤ cubeSide n)
    (hR : 0 < R) (hC : 2 + (2*u^2*spinSlope p - log (r/2)) + spinSlope p*R ≤ C)
    (eq : arcEnergy p r u = L) (k : Block m) (hk : k.val = ⌊(m:ℝ)*r⌋₊)
    (i : Fin (H k+1)) (hi : (i.val:ℝ) ≤ H k*u^2+R*W) :
    exp (-(m:ℝ)*L-C*cubeSide n) ≤ weight p (place (n:=m) k i) := by
  have h₀ : 0 < (m:ℝ) := by positivity
  have l : (m:ℝ)*r < (k.val:ℝ)+1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have h₁ : r/2 ≤ (k.val:ℝ)/m := (le_div_iff₀ h₀).mpr (by linarith)
  have ht := Bounds.round_div k hp hp' (by positivity) hm (by linarith : r < 1) hr.le h₁ hk
  have t : (H k:ℝ) = (m:ℝ)-2*k.val := by
    rw [H,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have h₂ : (H k:ℝ) ≤ (m:ℝ)*(1-2*r) + 2 := by linarith
  have h₃ := spin_slope_pos hp hp'
  have h₄ : 0 ≤ 2*u^2*spinSlope p - log (r/2) :=
    sub_nonneg.mpr ((log_nonpos (by positivity) (by linarith)).trans (by positivity))
  have h₅ : log ((m:ℝ)+1) ≤ cubeSide n := (log_le_log (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hmn) 1)).trans hl
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((m:ℝ)+1)^2)
  apply le_trans _ (weight_lower hp hp' hm _)
  rw [← exp_log (by positivity : 0 < ((m:ℝ)+1)^2),← exp_add,exp_le_exp,log_pow,
    Nat.cast_ofNat,← eq,arcEnergy]
  change _ ≤ -((m:ℝ)*spinDiv ((k.val:ℝ)/m) p + spinSlope p*i.val)
  linarith only [h₅,ht,mul_le_mul_of_nonneg_left hi h₃.le,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ u^2 * spinSlope p by positivity),
    mul_le_mul_of_nonneg_left hw (mul_pos h₃ hR).le,
    le_mul_of_one_le_right h₄ hs,mul_le_mul_of_nonneg_right hC (side_pos n)]

theorem carriers (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (un : c^2+s^2=1) (h : arcTie p q c s u v ℓ a b r)
    (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → n ≤ 2*m →
      Nonempty (Carrier p q c s (exp (-(m:ℝ)*bandLevel p q s a b r ℓ-C*cubeSide n)) ε m) := by
  obtain ⟨x,y,_⟩ := arc_level hp hp' hq hq' h
  obtain ⟨hu,_,hv,h₀,_,_,_,_,hr,hr',_⟩ := h
  let R := sqrt (spread u v / ε) + 1
  have hR : 0 < R := by unfold R; positivity
  have rad : spread u v ≤ ε*R^2 := by
    rw [← div_le_iff₀' he]
    exact (le_of_eq (sq_sqrt (by unfold spread; positivity)).symm).trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
  let C := max 1 (max (2 + (2*u^2*spinSlope p - log (r/2)) + spinSlope p*5)
    (2 + (2*(s*v-c*u)^2*spinSlope q - log (r/2)) + spinSlope q*R))
  have hv' : 0 < (1-2*r)*v^2 := mul_pos (by linarith) (sq_pos_of_pos hv)
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ready one_pos one_pos one_pos,
    short_scale (by positivity : 0 < 10/((1-2*r)*v^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/r))] with n h₁ h₂ h₃
  intro m hmn hnm
  let W := endpoint 1 n
  have hs₀ : 2 ≤ cubeSide n := by simpa only [one_mul,cubeSide] using h₁.2.1
  have hl : log ((n:ℝ)+1) ≤ cubeSide n := by
    apply le_trans (by simpa only [one_mul] using h₁.2.2.1 : _ ≤ (W:ℝ))
    exact Nat.floor_le (by have := side_pos n; rw [one_mul]; exact this) |>.trans (by rw [one_mul]; exact le_rfl)
  have hw : (W:ℝ) ≤ cubeSide n := by unfold W endpoint; rw [one_mul]; exact Nat.floor_le (side_pos n)
  have h₄ : cubeSide n < (W:ℝ)+1 := by unfold W endpoint; rw [one_mul]; exact Nat.lt_floor_add_one _
  have wp : 1 ≤ W := by exact_mod_cast (show (1:ℝ) ≤ W by linarith)
  have hu' : 1 ≤ r/2*m := by
    have z : (n:ℝ) ≤ 2*m := by exact_mod_cast hnm
    linarith [(div_le_iff₀ hr).mp h₃,mul_le_mul_of_nonneg_left z hr.le]
  have hm : 0 < m := by have := h₁.1; omega
  have kp := Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*r)
  have kt : 2*⌊(m:ℝ)*r⌋₊ ≤ m := by
    exact_mod_cast (show (2:ℝ)*⌊(m:ℝ)*r⌋₊ ≤ m by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
  let k : Block m := ⟨⌊(m:ℝ)*r⌋₊,by omega⟩
  have kt' : (1-2*r)*m ≤ (H k:ℝ) := by
    rw [H,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
    change _ ≤ (m:ℝ)-2*⌊(m:ℝ)*r⌋₊
    linarith
  let j := ⌊(H k:ℝ)*u^2⌋₊ + 1
  have jl : (H k:ℝ)*u^2 ≤ j := by rw [show j = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have ju : (j:ℝ) ≤ H k*u^2+1 := by unfold j; rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left (Nat.floor_le (by positivity)) _
  have fit : j+4*W < H k := by
    have z : (n:ℝ) ≤ 2*m := by exact_mod_cast hnm
    rw [div_mul_eq_mul_div,div_lt_iff₀ hv'] at h₂
    exact_mod_cast (show (j:ℝ)+4*W < (H k:ℝ) by
      linarith only [h₂,mul_le_mul_of_nonneg_right z hv'.le,mul_le_mul_of_nonneg_right kt' (sq_nonneg v),
        congrArg (fun z : ℝ => (H k:ℝ)*z) h₀,ju,hw,hs₀])
  have big : (H k:ℝ) ≤ ((↑(4*W:ℕ)):ℝ)^3 := by
    have e : (cubeSide n)^3 = (n:ℝ) := by
      rw [cubeSide,← rpow_mul_natCast (by positivity)]; norm_num
    apply le_trans (b:=(n:ℝ)) (by exact_mod_cast (show H k ≤ n by unfold H; omega))
    rw [← e,Nat.cast_mul,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (side_pos _) (by linarith) 3
  exact packet hc hs un hu hv h₀ hR rad k rfl wp big (Nat.succ_pos _) fit jl ju
    (band_weight hp hp' hr hr' hm hmn hu' (by linarith) hw hl (by norm_num)
      ((le_max_left _ _).trans (le_max_right _ _)) x k rfl)
    (band_weight hq hq' hr hr' hm hmn hu' (by linarith) hw hl hR
      ((le_max_right _ _).trans (le_max_right _ _)) y k rfl)

end SpinPair
