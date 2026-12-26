import PairPeak

noncomputable section
namespace SpinPair
open Finset GroupSampling GroupWidth SpinGrouped Real
set_option maxHeartbeats 1300000

def taper (κ d N : ℝ) (i : ℕ) := exp (-(κ/2*d*sqrt ((i:ℝ)/N)))
def fraction (κ d N J : ℝ) {M : ℕ} (i : Fin M) := taper κ d N i.val / J

variable {κ d N J S B α δ ε : ℝ} {M p n : ℕ}

theorem taper_le (hk : 0 < κ) (hd : 0 < d) (N : ℝ) (i : ℕ) :
    taper κ d N i ≤ 1 := exp_le_one_iff.mpr (by have := sqrt_nonneg ((i:ℝ)/N); exact neg_nonpos.mpr (by positivity))

theorem fraction_pos (hJ : 1 ≤ J) (κ d N : ℝ) (i : Fin M) : 0 < fraction κ d N J i :=
  div_pos (exp_pos _) (by linarith)

theorem fraction_le (hJ : 1 ≤ J) (hk : 0 < κ) (hd : 0 < d) (N : ℝ) (i : Fin M) :
    fraction κ d N J i ≤ 1 :=
  (div_le_one (by linarith : 0 < J)).mpr ((taper_le hk hd _ _).trans hJ)

theorem width_one {D : Type} [Fintype D] [Nonempty D] (f : D → Fin p) (M : ℕ)
    (hJ : 1 ≤ J) (hk : 0 < κ) (hd : 0 < d) (hn : 0 < N)
    (h : 3+2/step (κ/2) d N p ≤ J) :
    GroupSampling.width (fun z => segment M (f z)) (fraction κ d N J) ≤ 1 := by
  have jp : 0 < J := by linarith
  rw [GroupSampling.width,Nat.ceil_le,Nat.cast_one]
  apply sup'_le
  intro z _
  let g := segment M (f z)
  let x := fun i : Fin M => taper κ d N i.val
  have hx := load_valid g (a:=x) (fun i => exp_pos _) (fun i => taper_le hk hd N _)
  have hs : ∑ k, load g x k ≤ J := by
    have hi := segment_sum (f z) (f:=x) (by norm_num : (1:ℝ)/2 ≤ 1) (half_pos hk) hd hn
      (fun i => taper_le hk hd N _) (fun i => le_rfl)
    simp only [div_one] at hi
    exact hi.trans h
  apply le_trans (b:= ∑ k, load g x k / J)
  · apply sum_le_sum
    intro k _
    apply load_bound _ _ _ (div_nonneg (hx.1 k) jp.le)
    intro i eq
    have e := hx.2.2 i
    change g i = k at eq
    rw [eq] at e
    exact div_le_div_of_nonneg_right e jp.le
  rw [← sum_div]
  exact (div_le_one jp).mpr hs

def total (κ ε α : ℝ) := (8+32/((κ/2)^2*(ε/2))) * (1+(2/α)^3)
def scaleRoot (κ ε α δ : ℝ) := sqrt (total κ ε α / δ)
def front (κ ε α δ : ℝ) := (4*scaleRoot κ ε α δ/(κ/2*(α/2)))^2

theorem total_ge (hk : 0 < κ) (he : 0 < ε) (ha : 0 < α) : 1 ≤ total κ ε α := by
  unfold total
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [show 0 < 32/((κ/2)^2*(ε/2)) by positivity])
    (le_add_of_nonneg_right (by positivity))

theorem total_bound (hk : 0 < κ) (he : 0 < ε) (ha : 0 < α) (hd : 0 < d)
    (hn : 0 < N) (hp : 0 < p) (lo : ε/2*d ≤ (p:ℝ))
    (b : N/d^3 ≤ (2/α)^3) :
    3+2/step (κ/2) d N p ≤ total κ ε α := by
  have t := cubic_bound (half_pos hk) hd hn (half_pos he) lo
  have st := step_pos (half_pos hk) hd hn hp
  apply le_trans _ (t.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl b) (by positivity)))
  exact add_le_add (by norm_num) (div_le_div_of_nonneg_right (by norm_num) st.le)

theorem cutoff (hk : 0 < κ) (ha : 0 < α) (hs : 0 < S)
    (hn : 0 < n) (hd : α/2 * cubeSide n ≤ d) (i : ℕ)
    (hi : (4*S/(κ/2*(α/2)))^2 * cubeSide n ≤ (i:ℝ)) :
    S^4 * taper κ d n i ≤ 1 := by
  have np : 0 < (n:ℝ) := by positivity
  have cp : 0 < cubeSide n := by unfold cubeSide; positivity
  have eq : (cubeSide n)^3 = (n:ℝ) := by
    rw [cubeSide,← rpow_mul_natCast np.le]; norm_num
  have g : 4*S/(κ/2*(α/2))/cubeSide n ≤ sqrt ((i:ℝ)/n) := by
    rw [le_sqrt (by positivity) (by positivity),le_div_iff₀ np,← eq]
    apply le_trans _ hi
    field_simp
    exact le_rfl
  have q : 4*S ≤ κ/2*d*sqrt ((i:ℝ)/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (half_pos hk).le) (sqrt_nonneg _))
    rw [div_le_iff₀ cp,div_le_iff₀ (by positivity)] at g
    linarith only [g]
  have h : S ≤ exp S := by linarith [add_one_le_exp S]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h 4) (by unfold taper; positivity : 0 ≤ taper κ d n i))
  rw [taper,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
  linarith

end SpinPair
