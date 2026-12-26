import SpinOutside

noncomputable section
namespace SpinLattice
open Real Set QuantumCommon SpinGrouped
set_option maxHeartbeats 2100000
variable {n m b h k i j u : ℕ} {a β c s C : ℝ}

theorem exponent {A B d T : ℝ} (hn : 0 < n) (hmn : m ≤ n) (hA : 0 < A) (hB : 0 < B)
    (hd : d = (n:ℝ)-m) (hC : 1 ≤ C) (low : log A ≤ -(3*β*n))
    (move : |log B - (m:ℝ)/n*log A| ≤ T) (small : T ≤ β*d) :
    |A/B| ≤ factor (2*β) C d := by
  have b : (m:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hmn)
  have w := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr b)
  have t : (m:ℝ)/n*n = m := div_mul_cancel₀ _ (by positivity)
  have e : 3*β*((m:ℝ)/n*n) = 3*β*m := by rw [t]
  rw [abs_of_pos (div_pos hA hB)]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hC)
  rw [← log_le_log_iff (div_pos hA hB) (exp_pos _), log_exp,log_div hA.ne' hB.ne']
  rw [hd] at small ⊢
  linarith only [w,e,(abs_le.mp move).1,small]

theorem Band.ratio (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hm : 0 < m) (hmn : m ≤ n) (hl : n ≤ 2*m) (hC : 1 ≤ C)
    (hb : 2*b ≤ n) (hh : h = n-2*b) (hk : k = shrunk n m b) (hj : j ≤ h)
    (cost : overhead c s (distanceBound c s a) * (1+log (n:ℝ)) ≤ β*((n-m:ℕ):ℝ))
    (w : Band c s a β n m h k i j u) :
    let A := AngleCircle.entry c s h i j
    let B := AngleCircle.entry c s k (rescale n m i) (rescale n m j)
    0 < A ∧ 0 < B ∧ |A/B| ≤ factor (2*β) C ((n-m:ℕ):ℝ) := by
  have hn := hm.trans_le hmn
  have h₀ := w.large
  have hp : 0 < (m:ℝ)/n := by positivity
  obtain ⟨g,gh,k₀⟩ := shrink_height hm hmn hb hh hk
  have kp : 0 < k := Nat.cast_pos.mp ((mul_pos hp (by positivity)).trans_le g)
  have hhk : h ≤ 2*k := by
    have p : 1 ≤ 2*((m:ℝ)/n) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast hl
    exact_mod_cast (show (h:ℝ) ≤ 2*k by
      linarith only [mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (h:ℝ)),g])
  obtain ⟨X,Y⟩ := Band.tracks hc hs hu ha hn kp g hj w
  obtain ⟨o,r⟩ := Track.decay hc hs hu ha X w.step w.accuracy
  have px (t : ℕ) (ht : t < i) := (Track.steps hc hs hu ha X t (by omega)).pos
  have py (t : ℕ) (ht : t < rescale n m i) := (Track.steps hc hs hu ha Y t ht.le).pos
  have p := entry_positive hc hs Y.large Y.edge Y.side py
  have e := Track.coupled hc hs hu ha hn hmn X Y hhk gh
  have M := (Track.constants hc hs ha X).2
  have z := compare_logs hc hs h₀ (show i ≤ h by have := X.edge; omega) hj (by omega)
    kp Y.edge Y.side k₀ hp ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hmn))
    M (round_abs n m i) (round_abs n m j) gh px py e
  exact ⟨o,p,exponent hn hmn o p (Nat.cast_sub hmn) hC (by linarith only [r,w.length]) z cost⟩

namespace Cut
variable {p q L : ℝ} (e : Cut n p L) (f : Cut n q L)

def Outside (c s a β : ℝ) (m : ℕ) :=
  ∀ (b : Block n) (i j : Level (n:=n) b),
    retained p L (place b i) → retained q L (place b j) →
    (i ∉ Set.range (e.point b) ∨ j ∉ Set.range (f.point b)) →
    ∃ u, Band c s a β n m (n-2*b.val) (shrunk n m b.val) i.val j.val u

theorem far (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hm : 0 < m) (hmn : m ≤ n) (hl : n ≤ 2*m) (hC : 1 ≤ C)
    (cost : overhead c s (distanceBound c s a) * (1+log (n:ℝ)) ≤ β*((n-m:ℕ):ℝ))
    (w : e.Outside f c s a β m) : e.Far f c s β C m := by
  intro b i j hi hj h
  obtain ⟨u,t⟩ := w b i j hi hj h
  have z := Band.ratio hc hs hu ha hm hmn hl hC (b:=b.val) (by omega) rfl rfl
    (Nat.le_of_lt_succ j.isLt) cost t
  exact fun _ => ⟨z.2.1.ne',z.2.2⟩

end Cut
end SpinLattice
