import SpinFar

noncomputable section
namespace SpinLattice
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped GroupScales Filter
set_option maxHeartbeats 1600000

def minimumLoss (c s a κ ε β C : ℝ) :=
  max (scaleStart κ ε β C 6 0) (3 * max 1 (overhead c s (distanceBound c s a)) / β)

variable {p q c s a κ ε β C L α D : ℝ} {n m : ℕ}

def Layout (p q c s L a κ ε β C : ℝ) (n m : ℕ) :=
  ∃ (e : Cut n p L) (f : Cut n q L), e.Boxes f c s κ ε β C m ∧ e.Outside f c s a β m

theorem Layout.choose (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (ha : 0 < a) (he : 0 < ε) (hβ : 0 < β) (hC : 1 ≤ C)
    (hm : 0 < m) (hmn : m ≤ n) (hl : n ≤ 2*m)
    (hd : minimumLoss c s a κ ε β C * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ))
    (x : Layout p q c s L a κ ε β C n m) :
    Selection p q c s κ ε β C L n m := by
  obtain ⟨e,f,near,far⟩ := x
  let G := overhead c s (distanceBound c s a)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (hm.trans_le hmn)
  have t : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith)
  have H := (mul_le_mul_of_nonneg_right (le_max_left _ _) t).trans hd
  have P := (mul_le_mul_of_nonneg_right (le_max_right _ _) t).trans hd
  have g : 1 + log (n:ℝ) ≤ 3 * log ((n:ℝ)+1) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+1 by linarith)
    have z := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at z
    linarith [log_le_log (by linarith : 0 < (n:ℝ)) (le_add_of_nonneg_right zero_le_one)]
  change 3 * max 1 G / β * log ((n:ℝ)+1) ≤ _ at P
  rw [div_mul_eq_mul_div,div_le_iff₀' hβ] at P
  have l : 1+log (n:ℝ) ≤ β*((n-m:ℕ):ℝ) := by
    linarith only [P,g,mul_le_mul_of_nonneg_right (le_max_left 1 G) t]
  have u : G*(1+log (n:ℝ)) ≤ β*((n-m:ℕ):ℝ) := by
    have b := mul_le_mul_of_nonneg_left g (zero_le_one.trans (le_max_left 1 G))
    linarith only [b,P,mul_le_mul_of_nonneg_right (le_max_right 1 G)
      (add_nonneg zero_le_one (log_nonneg hn))]
  exact e.select f hp hp' hq hq' hm hmn (zero_le_one.trans hC) l
    (e.panels f hp hp' hq hq' hm hmn (zero_le_one.trans hC) he
      (zero_lt_one.trans_le (scale_initial hn he H).1) (scale_rounding hn he H).1 near)
    (e.far f hc hs hu ha hm hmn hl hC u far)

def Local (p q c s L a κ ε β C α D : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 2*m →
    D * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) →
    ((n-m:ℕ):ℝ) ≤ α*(n:ℝ)^((1:ℝ)/3) → Layout p q c s L a κ ε β C n m

def heightBound (κ ε α : ℝ) := (8+64/(κ^2*ε))*(1+(2/α)^3)
variable {X Y : Matrix (Fin 2) (Fin 2) ℂ}

theorem deliver (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ l, spinPairExact X Y p q c s l)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (ha : 0 < a) (hκ : 0 < κ) (he : 0 < ε) (hβ : 0 < β) (hC : 1 ≤ C)
    (hα : 0 < α) (hL : 0 < L) (hD : minimumLoss c s a κ ε β C ≤ D)
    (x : Local p q c s L a κ ε β C α D) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      D * log ((n:ℝ)+1) ≤ ((n-m:ℕ):ℝ) →
      ∃ K : ℕ, (K:ℝ) ≤ heightBound κ ε α*(1+(n:ℝ)/((n-m:ℕ):ℝ)^3) ∧
        spinOriginal X Y hx hy n m K (fun _ => exp (-(n:ℝ)*L)) := by
  have b : scaleStart κ ε β C 6 0 ≤ D := (le_max_left _ _).trans hD
  have b₀ := (scale_start_pos _ _ _ _ _ _).trans_le b
  filter_upwards [x,eventually_ready hα hL b₀,
    eventually_ready (by positivity : 0 < 2*α) hL b₀] with n g h h'
  obtain ⟨lo,l,hi,r⟩ := h
  have z := log_nonneg (show 1 ≤ (n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have u := mul_le_mul_of_nonneg_right b z
  have t := mul_le_mul_of_nonneg_right hD z
  intro m hm d
  let k := max m (n-endpoint α n)
  have v : k ≤ n := by unfold k; omega
  have j : 0 < k := by unfold k; omega
  have w : n ≤ 2*k := by
    have a₁ : 2*(endpoint α n:ℝ) < n := by
      have a₂ := (Nat.floor_lt (show 0 ≤ 2*α*(n:ℝ)^((1:ℝ)/3) by positivity)).mp h'.1
      have a₃ : (endpoint α n:ℝ) ≤ α*(n:ℝ)^((1:ℝ)/3) := Nat.floor_le (by positivity)
      linarith
    have a₄ : 2*endpoint α n < n := by exact_mod_cast a₁
    unfold k
    omega
  have d₁ : D * log ((n:ℝ)+1) ≤ ((n-k:ℕ):ℝ) := by
    rw [show n-k = min (n-m) (endpoint α n) by unfold k; omega,Nat.cast_min]
    exact le_min d hi
  have d₂ : ((n-k:ℕ):ℝ) ≤ α*(n:ℝ)^((1:ℝ)/3) :=
    (Nat.cast_le.mpr (show n-k ≤ endpoint α n by unfold k; omega)).trans
      (Nat.floor_le (by positivity))
  exact window hx hy basis hp hp' hq hq' hu hα hκ he hβ (zero_le_one.trans hC)
    hm lo l (u.trans d) (u.trans hi) r (Layout.choose hp hp' hq hq' hc hs hu ha he hβ hC
      j v w (t.trans d₁) (g k j v w d₁ d₂))

end SpinLattice
