import SpinAverage

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped Real
set_option maxHeartbeats 1300000

structure Bounds (h k M w : ℕ) where
  start : ℕ
  stop : ℕ
  high : start ≤ h
  low : M ≤ start+1
  upper : stop+w ≤ k
  lower : M+w ≤ stop+1

namespace Bounds
variable {h k M w n m : ℕ} (B : Bounds h k M w)

def initial (i : Fin M) : Fin (h+1) := ⟨B.start-i.val,by have := B.high; omega⟩
def finalAt (x : ℤ) : Fin (k+1) := ⟨min k ((B.stop:ℤ)-x).toNat,by omega⟩

theorem initial_val (i : Fin M) : ((B.initial i).val:ℝ) = (B.start:ℝ)-i.val := by
  exact Nat.cast_sub (by have := B.low; omega : i.val ≤ B.start)

theorem final_val {x : ℤ} (hx : x ∈ spanSet M w) :
    ((B.finalAt x).val:ℤ) = (B.stop:ℤ)-x := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  have := B.upper
  have := B.lower
  unfold finalAt
  dsimp only
  omega

theorem here_mem (i : Fin M) (z : Pair w) : here i z ∈ spanSet M w := by
  apply Finset.mem_Ico.mpr
  unfold here
  omega

def line : Line h k M w where
  src := B.initial
  dst := B.finalAt
  move := fun z => (B.stop:ℝ)-B.start+z.1.val-z.2.val
  descent := by
    intro i l
    rw [initial_val,initial_val]
    push_cast
    ring
  translation := by
    intro i z
    have g := congrArg (fun t : ℤ => (t:ℝ)) (B.final_val (here_mem i z))
    simp only [here,Int.cast_sub,Int.cast_add,Int.cast_natCast] at g
    rw [initial_val,here,g]
    ring

theorem src_injective : Function.Injective B.line.src := by
  intro i j h
  have g := congrArg Fin.val h
  change B.start-i.val = B.start-j.val at g
  have := B.low
  omega

theorem dst_injective (a : Fin (m/2+1)) (B : Bounds h (m-2*a.val) M w) :
    Set.InjOn (place a ∘ B.line.dst) (spanSet M w) := by
  intro x hx y hy e
  have g := congrArg (fun z : spinSpace m => (z.2.val:ℤ)) e
  change ((B.finalAt x).val:ℤ) = ((B.finalAt y).val:ℤ) at g
  rw [B.final_val hx,B.final_val hy] at g
  omega

theorem move_band (z : Pair w) :
    |B.line.move z - ((B.stop:ℝ)-B.start)| < (w:ℝ) := by
  change |(B.stop:ℝ)-B.start+z.1.val-z.2.val-((B.stop:ℝ)-B.start)| < (w:ℝ)
  have a : (z.1.val:ℝ) < w := by exact_mod_cast z.1.isLt
  have b : (z.2.val:ℝ) < w := by exact_mod_cast z.2.isLt
  have u : (0:ℝ) ≤ z.1.val := by positivity
  have v : (0:ℝ) ≤ z.2.val := by positivity
  exact abs_lt.mpr (by constructor <;> linarith)

variable {p r β d C : ℝ} (b : Fin (n/2+1)) (a : Fin (m/2+1))
    (D : Bounds (n-2*b.val) (m-2*a.val) M w)

def gap (p : ℝ) : ℝ :=
  (n:ℝ)*spinDiv ((b.val:ℝ)/n) p - (m:ℝ)*spinDiv ((a.val:ℝ)/m) p +
    spinSlope p * ((D.start:ℝ)-D.stop)

theorem gap_eq (p : ℝ) (i : Fin M) (x : ℤ) (hx : |x - (i.val:ℤ)| < (w:ℤ)) :
    rate p (place b (D.line.src i)) - rate p (place a (D.line.dst x)) =
      gap b a D p + spinSlope p * ((x:ℝ)-i.val) := by
  have e : x ∈ spanSet M w := by
    obtain ⟨_,_⟩ := abs_lt.mp hx
    apply Finset.mem_Ico.mpr
    omega
  have g := congrArg (fun t : ℤ => (t:ℝ)) (D.final_val e)
  simp only [Int.cast_sub,Int.cast_natCast] at g
  simp only [rate,place,line,initial_val,g,gap]
  ring

theorem gap_le (hp : 0 < p) (hp' : p < 1/2)
    (i : Fin M) (x : ℤ) (hx : |x - (i.val:ℤ)| < (w:ℤ)) :
    gap b a D p - spinSlope p*w ≤
      rate p (place b (D.line.src i)) - rate p (place a (D.line.dst x)) := by
  rw [gap_eq b a D p i x hx]
  have h : -(w:ℝ) ≤ (x:ℝ)-i.val := by exact_mod_cast (abs_lt.mp hx).1.le
  linarith only [mul_le_mul_of_nonneg_left h (spin_slope_pos hp hp').le]

theorem line_matches (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r) (hm : m ≤ n)
    (hC : spinUpper r / spinLower r ≤ C)
    (hb : 0 < b.val ∧ r ≤ (b.val:ℝ)/n ∧ (b.val:ℝ)/n ≤ 1/2-r)
    (ha : 0 < a.val ∧ r ≤ (a.val:ℝ)/m ∧ (a.val:ℝ)/m ≤ 1/2-r)
    (hedge : β*d + spinSlope p*w ≤ gap b a D p) :
    Matches p (share β C d M) w (weight p ∘ (place b ∘ D.line.src)) (place a ∘ D.line.dst) := by
  apply interior_matches hp hp' hr hm hC (dst_injective a D)
  intro i x hx
  exact ⟨hb,ha,(le_sub_iff_add_le.mpr hedge).trans (gap_le b a D hp hp' i x hx)⟩

theorem all_matches (hp : 0 < p) (hp' : p < 1/2)
    (hn : 0 < n) (hm : 0 < m) (hC : 1 ≤ C)
    (hedge : β*d + spinSlope p*w + 2*log ((m:ℝ)+1) ≤ gap b a D p) :
    Matches p (share β C d M) w (weight p ∘ (place b ∘ D.line.src)) (place a ∘ D.line.dst) := by
  apply scaled_matches (zero_le_one.trans hC) (dst_injective a D)
  intro i x hx
  apply le_trans (mul_one _).symm.le
  apply weighted_ratio hp hp' hn hm zero_le_one
  rw [mul_one]
  apply le_trans _ (le_mul_of_one_le_left (exp_pos (-β*d)).le hC)
  rw [show ((m:ℝ)+1)^2 = exp (2*log ((m:ℝ)+1)) by
        rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)],
      ← exp_add,exp_le_exp]
  simp only [Function.comp_apply]
  linarith only [gap_le b a D hp hp' i x hx,hedge]

def shifted (h k M w u : ℕ) (z : ℤ) (hu : u ≤ h) (hl : M ≤ u+1)
    (hs : (M:ℤ)+w ≤ (u:ℤ)+z+1) (ht : (u:ℤ)+z+w ≤ k) (hp : 0 ≤ (u:ℤ)+z) :
    Bounds h k M w where
  start := u
  stop := ((u:ℤ)+z).toNat
  high := hu
  low := hl
  upper := by omega
  lower := by omega

theorem shift_eq (h k M w u : ℕ) (z : ℤ) (hu : u ≤ h) (hl : M ≤ u+1)
    (hs : (M:ℤ)+w ≤ (u:ℤ)+z+1) (ht : (u:ℤ)+z+w ≤ k) (hp : 0 ≤ (u:ℤ)+z) :
    let E := shifted h k M w u z hu hl hs ht hp
    (E.stop:ℤ)-E.start = z := by
  dsimp only [shifted]
  omega

theorem entropy_step {x y : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r)
    (hy : r ≤ y) (hx : y ≤ x) (ht : x < 1) :
    spinDiv y p - spinDiv x p ≤ (x-y)*(-log r) := by
  have yp := hr.trans_le hy
  have xp := yp.trans_le hx
  have yq : 0 < 1-y := by linarith
  have xq := sub_pos.mpr ht
  have pq : 0 < 1-p := by linarith
  have bound (s t u : ℝ) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
      t*(log (s/u)-log (t/u)) ≤ s-t := by
    rw [log_div hs.ne' hu.ne',log_div ht.ne' hu.ne',sub_sub_sub_cancel_right,
      ← log_div hs.ne' ht.ne']
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hs ht)) ht.le
    rwa [mul_sub,mul_div_cancel₀ _ ht.ne',mul_one] at e
  have ls := bound y x p yp xp hp
  have lt := bound (1-y) (1-x) (1-p) yq xq pq
  have l : log ((1-y)/(1-p)) - log (y/p) ≤ -log r := by
    rw [log_div yq.ne' pq.ne',log_div yp.ne' hp.ne']
    linarith [log_nonpos yq.le (by linarith),log_le_log hr hy,
      log_le_log hp (show p ≤ 1-p by linarith)]
  unfold spinDiv
  linarith only [ls,lt,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hx)]

theorem round_div {x : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r)
    (hm : 0 < m) (ht : x < 1) (hx : 0 ≤ x) (ha : r ≤ (a.val:ℝ)/m)
    (hround : a.val = ⌊(m:ℝ)*x⌋₊) :
    (m:ℝ)*spinDiv ((a.val:ℝ)/m) p ≤ (m:ℝ)*spinDiv x p - log r := by
  have h₀ : 0 < (m:ℝ) := by positivity
  have lo : (a.val:ℝ) ≤ (m:ℝ)*x := by rw [hround]; exact Nat.floor_le (by positivity)
  have hi : (m:ℝ)*x < (a.val:ℝ)+1 := by rw [hround]; exact Nat.lt_floor_add_one _
  have g := (div_le_iff₀' h₀).mpr lo
  have h₁ := mul_le_mul_of_nonneg_left (entropy_step hp hp' hr ha g ht) h₀.le
  have h₂ : (m:ℝ)*(x-(a.val:ℝ)/m) ≤ 1 := by
    rw [mul_sub,mul_div_cancel₀ _ h₀.ne']
    linarith
  have h₃ : 0 ≤ -log r := neg_nonneg.mpr (log_nonpos hr.le (ha.trans (g.trans ht.le)))
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ h₃]

theorem rounded_gap {v : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hr : 0 < r)
    (hm : 0 < m) (hmn : m ≤ n) (hd : d = (n:ℝ)-m)
    (ha : r ≤ (a.val:ℝ)/m) (hround : a.val = ⌊(m:ℝ)*((b.val:ℝ)/n)⌋₊)
    (ht : (D.stop:ℤ)-D.start = ⌊d*v⌋) :
    d*(spinDiv ((b.val:ℝ)/n) p - spinSlope p*v) + log r ≤ gap b a D p := by
  have hn : 0 < n := hm.trans_le hmn
  have lt : (b.val:ℝ)/n < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show b.val < n by omega))
  have e := round_div a hp hp' hr hm lt (by positivity) ha hround
  have u : (D.stop:ℝ)-D.start ≤ d*v := by
    have l := Int.floor_le (d*v)
    rw [← ht,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at l
    exact l
  rw [hd] at u ⊢
  unfold gap
  linarith only [e,mul_le_mul_of_nonneg_left u (spin_slope_pos hp hp').le]

theorem round_interior (hr : 0 < r) (hm : 0 < m) (hmn : m ≤ n)
    (hs : 1 ≤ r*m) (hb : 2*r ≤ (b.val:ℝ)/n) (hu : (b.val:ℝ)/n ≤ 1/2-r)
    (hround : a.val = ⌊(m:ℝ)*((b.val:ℝ)/n)⌋₊) :
    (0 < b.val ∧ r ≤ (b.val:ℝ)/n ∧ (b.val:ℝ)/n ≤ 1/2-r) ∧
    (0 < a.val ∧ r ≤ (a.val:ℝ)/m ∧ (a.val:ℝ)/m ≤ 1/2-r) := by
  have hn : 0 < n := hm.trans_le hmn
  have mp : 0 < (m:ℝ) := by positivity
  have lo : (a.val:ℝ) ≤ (m:ℝ)*((b.val:ℝ)/n) := by
    rw [hround]
    exact Nat.floor_le (by positivity)
  have hi : (m:ℝ)*((b.val:ℝ)/n) < (a.val:ℝ)+1 := by
    rw [hround]
    exact Nat.lt_floor_add_one _
  have hl : r ≤ (a.val:ℝ)/m :=
    (le_div_iff₀ mp).mpr (by linarith [mul_le_mul_of_nonneg_left hb mp.le])
  refine ⟨⟨?_,by linarith,hu⟩,?_,hl,((div_le_iff₀' mp).mpr lo).trans hu⟩
  · exact Nat.cast_pos.mp (show 0 < (b.val:ℝ) by
      linarith [(le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hb,
        mul_pos hr (by positivity : 0 < (n:ℝ))])
  · exact Nat.cast_pos.mp (show 0 < (a.val:ℝ) by linarith [(le_div_iff₀ mp).mp hl])

theorem rounded_matches {v ε : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hr : 0 < r) (hm : 0 < m) (hmn : m ≤ n) (hd : d = (n:ℝ)-m)
    (hC : spinUpper r / spinLower r ≤ C)
    (hs : 1 ≤ r*m) (hb : 2*r ≤ (b.val:ℝ)/n) (hu : (b.val:ℝ)/n ≤ 1/2-r)
    (hround : a.val = ⌊(m:ℝ)*((b.val:ℝ)/n)⌋₊)
    (ht : (D.stop:ℤ)-D.start = ⌊d*v⌋) (hw : (w:ℝ) ≤ ε*d)
    (hL : 2*β + spinSlope p*(v+ε) ≤ spinDiv ((b.val:ℝ)/n) p)
    (hd' : -log r ≤ β*d) :
    Matches p (share β C d M) w (weight p ∘ (place b ∘ D.line.src)) (place a ∘ D.line.dst) := by
  obtain ⟨ib,ia⟩ := round_interior b a hr hm hmn hs hb hu hround
  apply line_matches b a D hp hp' hr hmn hC ib ia
  have dn : 0 ≤ d := hd.symm ▸ sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  apply le_trans _ (rounded_gap b a D hp hp' hr hm hmn hd ia.2.1 hround ht)
  linarith only [hd',mul_le_mul_of_nonneg_left hw (spin_slope_pos hp hp').le,
    mul_le_mul_of_nonneg_left hL dn]

theorem rounded_move {v : ℝ} (ht : (B.stop:ℤ)-B.start = ⌊d*v⌋) (z : Pair w) :
    |B.line.move z-d*v| < (w:ℝ)+1 := by
  have h₀ := Int.floor_le (d*v)
  have h₁ := Int.lt_floor_add_one (d*v)
  rw [← ht,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at h₀ h₁
  obtain ⟨u,l⟩ := abs_lt.mp (B.move_band z)
  exact abs_lt.mpr (by constructor <;> linarith)

theorem near_contact {z x ε η L : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hz : 0 < z) (hz' : z < 1/2) (hr : 0 < r) (hrz : 2*r < z) (hrz' : z < 1/2-r)
    (hl : L = spinDiv z p + spinSlope p*((1-2*z)*x))
    (hsl : 2*β + spinSlope p*(η+ε) < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t-z| < δ →
      2*r ≤ t ∧ t ≤ 1/2-r ∧
      2*β + spinSlope p*(-((1-2*z)*x)+η+ε) ≤ spinDiv t p := by
  have h : ContinuousAt (fun t : ℝ => spinDiv t p) z := by
    have h₁ : z / p ≠ 0 := (div_pos hz hp).ne'
    have h₂ : (1-z)/(1-p) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    unfold spinDiv
    fun_prop (disch := first | assumption | positivity)
  have gt : 2*β + spinSlope p*(-((1-2*z)*x)+η+ε) < spinDiv z p := by linarith only [hl,hsl]
  have g := h.eventually (lt_mem_nhds gt)
  obtain ⟨δ,hδ,f⟩ := Metric.eventually_nhds_iff.mp g
  refine ⟨min δ (min (z-2*r) (1/2-r-z)),lt_min hδ (lt_min (by linarith) (by linarith)),?_⟩
  intro t ht
  rw [lt_min_iff,lt_min_iff] at ht
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht.2.1
  obtain ⟨h₃,h₄⟩ := abs_lt.mp ht.2.2
  exact ⟨by linarith,by linarith,le_of_lt (f (show dist t z < δ by
    rw [Real.dist_eq]
    exact ht.1))⟩

end Bounds
end SpinLattice
