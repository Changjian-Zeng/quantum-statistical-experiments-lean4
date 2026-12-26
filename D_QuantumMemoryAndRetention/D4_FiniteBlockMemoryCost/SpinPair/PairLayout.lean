import PairEnergy

noncomputable section
namespace SpinPair
open Real QuantumCommon SpinGrouped SpinLattice GroupScales Filter
set_option maxHeartbeats 2900000

variable {p q c s u v ℓ a b r κ ε β C A d : ℝ} {n m : ℕ}

theorem rotation_cost (hβ : 0 < β) (hn : 1 ≤ (n:ℝ))
    (hd : minimumLoss c s A κ ε β C * log ((n:ℝ)+1) ≤ d) :
    1 + log (n:ℝ) ≤ β*d ∧ overhead c s (distanceBound c s A) * (1+log (n:ℝ)) ≤ β*d := by
  let G := overhead c s (distanceBound c s A)
  have t : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith)
  have P := (mul_le_mul_of_nonneg_right (le_max_right _ _) t).trans hd
  have g : 1 + log (n:ℝ) ≤ 3 * log ((n:ℝ)+1) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+1 by linarith)
    have z := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at z
    linarith [log_le_log (by linarith : 0 < (n:ℝ)) (le_add_of_nonneg_right zero_le_one)]
  change 3 * max 1 G / β * log ((n:ℝ)+1) ≤ _ at P
  rw [div_mul_eq_mul_div,div_le_iff₀' hβ] at P
  constructor
  · linarith only [P,g,mul_le_mul_of_nonneg_right (le_max_left 1 G) t]
  have j := mul_le_mul_of_nonneg_left g (zero_le_one.trans (le_max_left 1 G))
  linarith only [j,P,mul_le_mul_of_nonneg_right (le_max_right 1 G)
    (add_nonneg zero_le_one (log_nonneg hn))]

def Focus (p q c s L κ ε β C α : ℝ) :=
  ∀ᶠ n : ℕ in atTop,
    let d := (endpoint α n:ℝ)
    let m := n-endpoint α n
    1+log (n:ℝ) ≤ β*d ∧
    scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d ∧
    ∃ (e : Cut n p L) (f : Cut n q L),
      e.Near f c s κ ε β C m ∧ e.Far f c s β C m ∧
      (∀ T μ : ℝ, exp (-(n:ℝ)*L + spinSlope p*(T+1)) ≤ exp (-β*d)*μ →
        0 < μ → Good p L T (factor β C d*μ) e) ∧
      (∀ T μ : ℝ, exp (-(n:ℝ)*L + spinSlope q*(T+1)) ≤ exp (-β*d)*μ →
        0 < μ → Good q L T (factor β C d*μ) f)

theorem half_endpoint {α : ℝ} {n : ℕ} (ha : 0 < α) (hn : 2*α * cubeSide n < n) :
    n ≤ 2*(n-endpoint α n) := by
  have h : (endpoint α n:ℝ) ≤ α*cubeSide n := Nat.floor_le (mul_nonneg ha.le (side_pos n))
  have u : 2*endpoint α n < n := by
    exact_mod_cast (show 2*(endpoint α n:ℝ) < n by linarith)
  omega

theorem focus (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2=1) (h : arcTie p q c s u v ℓ a b r)
    (hL : 0 < bandLevel p q s a b r ℓ) :
    ∃ κ ε β C α : ℝ, 0 < κ ∧ 0 < ε ∧ 0 < β ∧ 1 ≤ C ∧ 0 < α ∧
      Focus p q c s (bandLevel p q s a b r ℓ) κ ε β C α := by
  obtain ⟨T⟩ := setup hp hp' hq hq' hc hs unit h hL
  have tie := h
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := tie
  obtain ⟨l₀,r₀,_⟩ := arc_level hp hp' hq hq' h
  obtain ⟨σ₁,hs₁,h₁⟩ := peak_radius (x:=u^2) hp hp' hr hr' T.rho l₀
  obtain ⟨σ₂,hs₂,h₂⟩ := peak_radius (x:=(s*v-c*u)^2) hq hq' hr hr' T.rho r₀
  let σ := min T.ρ (min σ₁ σ₂)
  have hσ : 0 < σ := lt_min T.rho (lt_min hs₁ hs₂)
  have kσ : σ ≤ T.ρ := min_le_left _ _
  obtain ⟨A,hA,γ,hγ,F⟩ := uniform hp hp' hq hq' hc hs unit h hσ
  obtain ⟨_,_,γ₀,hγ₀,F₀⟩ := uniform hp hp' hq hq' hc hs unit h T.rho
  obtain ⟨α,hα,G⟩ := widths T.rho T.eta T.tau ha hb
  let C := max 1 (spinUpper T.R / spinLower T.R)
  let β := min γ T.β₀
  have hβ : 0 < β := lt_min hγ T.beta
  let D := max 1 (minimumLoss c s A T.η T.ε β C)
  have hD : 1 ≤ D := le_max_left _ _
  have lo : scaleStart T.η T.ε β C 6 0 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨T.η,T.ε,β,C,α,T.eta,T.eps,hβ,hC,hα,?_⟩
  filter_upwards [F,F₀,G,loss_scale hβ T.delta T.radius,
    eventually_ready hα hL (zero_lt_one.trans_le hD),
    short_scale (by positivity : 0 < 2*α)] with n f f₀ g z g₀ w₀
  let d := (endpoint α n:ℝ)
  let m := n-endpoint α n
  have hm : 0 < m := Nat.sub_pos_of_lt g₀.1
  have hmn : m ≤ n := Nat.sub_le _ _
  have hl : n ≤ 2*m := half_endpoint hα w₀
  have diff : d = ((n-m:ℕ):ℝ) := by unfold d m; rw [Nat.sub_sub_self g₀.1.le]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hm.trans_le hmn
  have t := log_nonneg (show 1 ≤ (n:ℝ)+1 by linarith)
  have d₀ : D * log ((n:ℝ)+1) ≤ d := g₀.2.2.1
  have d₁ : d ≤ α*(n:ℝ)^((1:ℝ)/3) := Nat.floor_le (by positivity)
  have d₂ := (mul_le_mul_of_nonneg_right lo t).trans d₀
  have hd := (scale_initial hn T.eps d₂).1
  have hw := (scale_rounding hn T.eps d₂).1
  obtain ⟨sz,cost,w⟩ := z m hl d ((le_mul_of_one_le_left t hD).trans d₀)
  obtain ⟨X,x,o⟩ := clip n p (bandLevel p q s a b r ℓ) r (u^2) T.ρ
  obtain ⟨Y,y,O⟩ := clip n q (bandLevel p q s a b r ℓ) r ((s*v-c*u)^2) T.ρ
  obtain ⟨U,u₀,_⟩ := clip n p (bandLevel p q s a b r ℓ) r (u^2) σ
  obtain ⟨V,v₀,_⟩ := clip n q (bandLevel p q s a b r ℓ) r ((s*v-c*u)^2) σ
  have out := (f m hm hmn hl β (min_le_left _ _) U V u₀ v₀).1
  have tall := (f₀ m hm hmn hl 0 hγ₀.le X Y x y).2
  obtain ⟨low,rot⟩ := rotation_cost hβ hn
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) t).trans d₀)
  have boxes : X.Boxes Y c s T.η T.ε β C m := by
    intro k i j
    have hs₀ := (mul_le_mul_of_nonneg_right T.tall (Nat.cast_nonneg (α:=ℝ) n)).trans (tall k i j)
    obtain ⟨L,hP,cube,t₀,t₁,t₂⟩ := g _ hs₀ d d₁
    rw [← diff]
    exact T.box hp hp' hq hq' hc unit h X Y x y o O hm hmn (le_max_right _ _)
      (min_le_right _ _) d diff hd hw sz cost w k i j hP cube t₀ t₁ t₂
  have near := X.panels Y hp hp' hq hq' hm hmn (zero_le_one.trans hC) T.eps
    (diff ▸ zero_lt_one.trans_le hd) (by rw [← diff]; exact hw) boxes
  refine ⟨low,d₂,trim X r σ,trim Y r σ,trim_near near _ _,
    Cut.far _ _ hc hs unit hA hm hmn hl hC (by rw [← diff]; exact rot)
      (trim_far kσ x u₀ y v₀ out),?_,?_⟩
  · exact fun _ _ => good_bound hp hp' (hm.trans_le hmn) x o (by linarith [T.left',T.rho])
      (fun z u => h₁ z (u.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) hC
  exact fun _ _ => good_bound hq hq' (hm.trans_le hmn) y O (by linarith [T.right',T.rho])
    (fun z u => h₂ z (u.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) hC

end SpinPair
