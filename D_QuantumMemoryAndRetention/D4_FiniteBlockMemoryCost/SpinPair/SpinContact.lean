import SpinCut
import QuantumCommon.ArcQuantum

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped Real Set
set_option maxHeartbeats 1400000

variable {p q c s u v ℓ a b r x y z δ κ τ : ℝ} {n : ℕ}

def contactEnergy (p z x : ℝ) := spinDiv z p + (1-2*z)*spinSlope p*x
def contactArc (c s x : ℝ) := (s*sqrt (1-x)-c*sqrt x)^2
def contactLoss (n : ℕ) := 4*log ((n:ℝ)+1)/n
def contactFloor (a b r : ℝ) := ((a+b)*(1/2-r)^2/8)/(1+(a+b)*(1/2-r)/4)

def blockFraction {n : ℕ} (k : Block n) := (k.val:ℝ)/n
def levelFraction {n : ℕ} (k : Block n) (i : Level (n:=n) k) :=
  (i.val:ℝ)/((n-2*k.val:ℕ):ℝ)

theorem contact_loss_nonneg (n : ℕ) : 0 ≤ contactLoss n :=
  div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by simp))) (by positivity)

theorem block_fraction (hn : 0 < n) (k : Block n) :
    blockFraction (n:=n) k ∈ Icc (0:ℝ) (1/2) ∧
    ((n-2*k.val:ℕ):ℝ)/n = 1-2*blockFraction (n:=n) k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : 2*k.val ≤ n := by omega
  unfold blockFraction
  refine ⟨⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩,?_⟩
  · linarith only [show (2:ℝ)*k.val ≤ n by exact_mod_cast h]
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,sub_div,div_self hp.ne',mul_div_assoc]

theorem level_fraction (k : Block n) (i : Level (n:=n) k) :
    levelFraction k i ∈ Icc (0:ℝ) 1 ∧
    ((n-2*k.val:ℕ):ℝ)*levelFraction k i = i.val := by
  have le : i.val ≤ n-2*k.val := by omega
  unfold levelFraction
  by_cases ht : n-2*k.val = 0
  · have hi : i.val = 0 := by omega
    simp [ht,hi]
  have h : 0 < ((n-2*k.val:ℕ):ℝ) := by positivity
  exact ⟨⟨by positivity,(div_le_one h).mpr (Nat.cast_le.mpr le)⟩,mul_div_cancel₀ _ h.ne'⟩

theorem retained_energy {L : ℝ} (hn : 0 < n) (k : Block n) (i : Level (n:=n) k)
    (hi : retained p L (place k i)) :
    contactEnergy p (blockFraction (n:=n) k) (levelFraction k i) ≤ L + contactLoss n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have w := (block_fraction hn k).2
  have d := (level_fraction k i).2
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [contactEnergy,← w,contactLoss,mul_add,mul_add,mul_div_cancel₀ _ hp.ne',
    ← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hp.ne',mul_right_comm _ (spinSlope p),d]
  change (n:ℝ)*spinDiv (blockFraction (n:=n) k) p + spinSlope p*i.val ≤ _ at hi
  linarith only [hi]

theorem contact_arc_le (hu : c^2+s^2 = 1) (hx : x ∈ Icc (0:ℝ) 1) :
    contactArc c s x ≤ 1 := by
  have e : contactArc c s x + (c*sqrt (1-x) + s*sqrt x)^2 = 1 := by
    calc
      _ = (c^2+s^2)*((sqrt (1-x))^2+(sqrt x)^2) := by unfold contactArc; ring
      _ = 1 := by rw [hu,sq_sqrt (sub_nonneg.mpr hx.2),sq_sqrt hx.1]; ring
  linarith only [e,sq_nonneg (c*sqrt (1-x)+s*sqrt x)]

theorem contact_cross (hu : u^2+v^2 = 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (x-u^2)^2 ≤ (u*sqrt (1-x)-v*sqrt x)^2 := by
  have id : x-u^2 = (v*sqrt x-u*sqrt (1-x))*(v*sqrt x+u*sqrt (1-x)) := by
    rw [mul_comm (v*sqrt x-u*sqrt (1-x)),← sq_sub_sq,mul_pow,mul_pow,sq_sqrt hx.1,sq_sqrt (sub_nonneg.mpr hx.2)]
    linarith only [congrArg (fun w : ℝ => w*x) hu]
  have bound : (v*sqrt x+u*sqrt (1-x))^2 ≤ 1 := by
    have b := contact_arc_le (c := u) (s := -v) (x := 1-x)
      (by rw [neg_sq,hu]) (by constructor <;> linarith [hx.1,hx.2])
    rw [contactArc,sub_sub_cancel,neg_mul,← neg_add',neg_sq] at b
    exact b
  rw [id,mul_pow,sub_sq_comm (v*sqrt x)]
  exact mul_le_of_le_one_right (sq_nonneg _) bound

/-- Closed endpoints are included, even for zero block index or zero spin. -/
theorem contact_identity
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : z ∈ Icc (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1) :
    a*contactEnergy p z x + b*contactEnergy q z (contactArc c s x) =
      (a+b)*(bandLevel p q s a b r ℓ + spinDiv z r +
        (1-2*z)*spinSlope r*(u*sqrt (1-x)-v*sqrt x)^2) := by
  have ei := sq_sqrt hx.1
  have ej := sq_sqrt (sub_nonneg.mpr hx.2)
  have h0 : Complex.normSq ((sqrt x:ℝ):ℂ) + Complex.normSq ((sqrt (1-x):ℝ):ℂ) = 1 := by
    simp only [Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,← sq]
    linarith
  have e := arc_complex_identity hp hp' hq hq' h hz.1 hz.2 h0
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
    arc_real_field,arc_real_field,arc_real_field,arcEnergy,arcEnergy,arcEnergy,ei] at e
  rw [add_assoc (bandLevel p q s a b r ℓ)]
  exact e

theorem contact_quadratic
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hz : z ∈ Icc (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1)
    (h₁ : contactEnergy p z x ≤ bandLevel p q s a b r ℓ + δ)
    (h₂ : contactEnergy q z y ≤ bandLevel p q s a b r ℓ + δ) :
    (a+b)*((z-r)^2/4+(1-2*z)*spinSlope r*(x-u^2)^2) ≤
      (a+b)*δ + (1-2*z)*(contactArc c s x-y) := by
  have id := contact_identity hp hp' hq hq' h hz hx
  obtain ⟨_,_,_,unit,_,_,ha,hb,hr,hr',_,eb,_⟩ := h
  have e : b*contactEnergy q z (contactArc c s x) =
      b*contactEnergy q z y + (1-2*z)*(contactArc c s x-y) := by
    unfold contactEnergy
    linear_combination (1-2*z)*(contactArc c s x-y)*eb
  rw [e] at id
  have h3 := mul_le_mul_of_nonneg_left (contact_cross unit hx)
    (mul_nonneg (show 0 ≤ 1-2*z by linarith [hz.2]) (spin_slope_pos hr hr').le)
  have h4 := arc_div_closed hz.1 hz.2 hr hr'
  linarith only [id,mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb.le,
    mul_le_mul_of_nonneg_left (add_le_add h4 h3) (add_pos ha hb).le]

theorem retained_quadratic
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (h : arcTie p q c s u v ℓ a b r) (hn : 0 < n)
    (k : Block n) (i j : Level (n:=n) k)
    (hi : retained p (bandLevel p q s a b r ℓ) (place k i))
    (hj : retained q (bandLevel p q s a b r ℓ) (place k j)) :
    let z := blockFraction (n:=n) k
    let x := levelFraction k i
    let y := levelFraction k j
    (a+b)*((z-r)^2/4+(1-2*z)*spinSlope r*(x-u^2)^2) ≤
      (a+b)*contactLoss n + (1-2*z)*(contactArc c s x-y) :=
  contact_quadratic hp hp' hq hq' h (block_fraction hn k).1 (level_fraction k i).1
    (retained_energy hn k i hi) (retained_energy hn k j hj)

theorem contact_floor_pos (ha : 0 < a) (hb : 0 < b) (hr : r < 1/2) :
    0 < contactFloor a b r := by
  have t := sub_pos.mpr hr
  unfold contactFloor
  positivity

theorem contact_floor (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : r < 1/2)
    (hu : c^2+s^2 = 1) (hz : z ∈ Icc (0:ℝ) (1/2))
    (hx : x ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (small : δ ≤ (1/2-r)^2/8)
    (e : (a+b)*((z-r)^2/4+(1-2*z)*spinSlope r*(x-u^2)^2) ≤
      (a+b)*δ + (1-2*z)*(contactArc c s x-y)) :
    contactFloor a b r ≤ 1-2*z := by
  have t := sub_pos.mpr hr'
  have p := add_pos ha hb
  have w : 0 ≤ 1-2*z := by linarith [hz.2]
  have le := mul_le_of_le_one_right w (by linarith [contact_arc_le hu hx] :
    contactArc c s x-y ≤ 1)
  have n := mul_nonneg p.le
    (mul_nonneg (mul_nonneg w (spin_slope_pos hr hr').le) (sq_nonneg (x-u^2)))
  rw [contactFloor,div_le_iff₀ (by positivity)]
  linarith only [e,n,le,mul_le_mul_of_nonneg_left small p.le,
    mul_nonneg p.le (sq_nonneg (1-2*z))]

theorem near_contact (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hr' : r < 1/2)
    (hz : z ∈ Icc (0:ℝ) (1/2)) (hd : 0 ≤ δ) (hk : 0 < κ) (hw : κ ≤ 1-2*z)
    (e : (a+b)*((z-r)^2/4+(1-2*z)*spinSlope r*(x-u^2)^2) ≤
      (a+b)*δ + (1-2*z)*(contactArc c s x-y)) :
    y - (a+b)*δ/κ ≤ contactArc c s x ∧
    (∀ τ : ℝ, 0 ≤ τ → contactArc c s x-y ≤ τ →
      (z-r)^2/4 + κ*spinSlope r*(x-u^2)^2 ≤ δ + τ/(a+b)) := by
  have p := add_pos ha hb
  have w := hk.trans_le hw
  have h := spin_slope_pos hr hr'
  have lo := mul_nonneg p.le
    (add_nonneg (show 0 ≤ (z-r)^2/4 by positivity)
      (mul_nonneg (mul_nonneg w.le h.le) (sq_nonneg (x-u^2))))
  constructor
  · by_cases hy : y ≤ contactArc c s x
    · exact (sub_le_self _ (by positivity : 0 ≤ (a+b)*δ/κ)).trans hy
    have r₀ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (le_of_not_ge hy))
    rw [sub_le_comm,le_div_iff₀ hk]
    linarith only [e,lo,r₀]
  intro τ ht bound
  have ht₁ := (mul_le_mul_of_nonneg_left bound w.le).trans
    (mul_le_of_le_one_left ht (by linarith [hz.1]))
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw h.le)
      (sq_nonneg (x-u^2))) p.le
  apply (mul_le_mul_iff_right₀ p).mp
  rw [mul_add (a+b) δ,mul_div_cancel₀ _ p.ne']
  linarith only [e,h₁,ht₁]

theorem retained_contact
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : c^2+s^2 = 1) (h : arcTie p q c s u v ℓ a b r) (hn : 0 < n)
    (k : Block n) (i j : Level (n:=n) k)
    (hi : retained p (bandLevel p q s a b r ℓ) (place k i))
    (hj : retained q (bandLevel p q s a b r ℓ) (place k j))
    (small : contactLoss n ≤ (1/2-r)^2/8) :
    let z := blockFraction (n:=n) k
    let x := levelFraction k i
    let y := levelFraction k j
    let κ := contactFloor a b r
    0 < κ ∧ κ ≤ ((n-2*k.val:ℕ):ℝ)/n ∧
    y - (a+b)*contactLoss n/κ ≤ contactArc c s x ∧
    (∀ τ : ℝ, 0 ≤ τ → contactArc c s x-y ≤ τ →
      (z-r)^2/4 + κ*spinSlope r*(x-u^2)^2 ≤ contactLoss n + τ/(a+b)) := by
  have e := retained_quadratic hp hp' hq hq' h hn k i j hi hj
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h
  have hz := (block_fraction hn k).1
  have hk := contact_floor_pos ha hb hr'
  have w := contact_floor ha hb hr hr' hc hz (level_fraction k i).1 (level_fraction k j).1.1
    small e
  exact ⟨hk,w.trans_eq (block_fraction hn k).2.symm,
    near_contact ha hb hr hr' hz (contact_loss_nonneg n) hk w e⟩

theorem retained_range
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2 = 1)
    (h : arcTie p q c s u v ℓ a b r) (hn : 0 < n)
    (k : Block n) (i j : Level (n:=n) k)
    (hi : retained p (bandLevel p q s a b r ℓ) (place k i))
    (hj : retained q (bandLevel p q s a b r ℓ) (place k j))
    (small : contactLoss n ≤ (1/2-r)^2/8)
    (narrow : contactLoss n < contactFloor a b r * spinSlope r * (s^2-u^2)^2) :
    levelFraction k i < s^2 := by
  by_contra! bad
  obtain ⟨hk,hw,_⟩ := retained_contact hp hp' hq hq' unit h hn k i j hi hj small
  rw [(block_fraction hn k).2] at hw
  have hz := (block_fraction hn k).1
  have w := hk.trans_le hw
  have hi' := retained_energy hn k i hi
  have bound := (add_le_add_right
    (mul_le_mul_of_nonneg_left bad (mul_pos w (spin_slope_pos hp hp')).le)
      (spinDiv (blockFraction (n:=n) k) p)).trans hi'
  have e := contact_quadratic hp hp' hq hq' h hz
    (show s^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg _,by nlinarith only [unit,sq_nonneg c]⟩)
    bound (retained_energy hn k j hj)
  obtain ⟨_,_,_,_,_,_,ha,hb,hr,hr',_⟩ := h
  have z := (near_contact ha hb hr hr' hz (contact_loss_nonneg n) hk hw e).2 0 le_rfl
  have b₀ : contactArc c s (s^2) = 0 := by
    rw [contactArc,show 1-s^2 = c^2 by linarith,sqrt_sq hc.le,sqrt_sq hs.le,
      mul_comm s c,sub_self,zero_pow (by decide : 2 ≠ 0)]
  have e₀ := z (by rw [b₀]; exact sub_nonpos.mpr (level_fraction k j).1.1)
  rw [zero_div,add_zero] at e₀
  exact narrow.not_ge ((le_add_of_nonneg_left (by positivity)).trans e₀)

end SpinLattice

#print axioms SpinLattice.contactEnergy
#print axioms SpinLattice.contactArc
#print axioms SpinLattice.contactLoss
#print axioms SpinLattice.contactFloor
#print axioms SpinLattice.blockFraction
#print axioms SpinLattice.levelFraction
#print axioms SpinLattice.contact_loss_nonneg
#print axioms SpinLattice.block_fraction
#print axioms SpinLattice.level_fraction
#print axioms SpinLattice.retained_energy
#print axioms SpinLattice.contact_arc_le
#print axioms SpinLattice.contact_cross
#print axioms SpinLattice.contact_identity
#print axioms SpinLattice.contact_quadratic
#print axioms SpinLattice.retained_quadratic
#print axioms SpinLattice.contact_floor_pos
#print axioms SpinLattice.contact_floor
#print axioms SpinLattice.near_contact
#print axioms SpinLattice.retained_contact
#print axioms SpinLattice.retained_range
