import TailBounds
noncomputable section
namespace WindowBridge
open Real ConsumerShift ConsumerGrid Grid15
set_option maxHeartbeats 1200000

theorem rounding {a K h b t : ℝ} {N : ℕ} (hh : 0 < h) (hn : K/h+3 < N)
    (ht : t ∈ Set.Icc a (a+K)) (j : ℤ) (hj : j = ⌊(b+a)/h⌋) :
    ∃ m : ℕ, m+1 ≤ N ∧
      ⌊(b+t)/h⌋ ≤ j+m ∧ j+((m+1:ℕ):ℤ)+1 ≤ ⌊(b+3*h+t)/h⌋ ∧
      (m:ℝ)*h ≤ t-a+h ∧ t-a+h ≤ ((m+1:ℕ):ℝ)*h := by
  subst j
  let m := ⌊(t-a+h)/h⌋₊
  have nz : 0 ≤ (t-a+h)/h := div_nonneg (by linarith [ht.1]) hh.le
  have u : (m:ℝ) ≤ (t-a+h)/h := Nat.floor_le nz
  have l : (t-a+h)/h < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have um := (le_div_iff₀ hh).mp u
  have lm := (div_lt_iff₀ hh).mp l
  have x := (le_div_iff₀ hh).mp (Int.floor_le ((b+a)/h))
  have y := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((b+a)/h))
  refine ⟨m,?_,?_,?_,um,by push_cast; exact lm.le⟩
  · have r : (m:ℝ)+1 ≤ N := by
      have k : (t-a+h)/h ≤ K/h+1 := by
        rw [div_add_one hh.ne']
        exact div_le_div_of_nonneg_right (by linarith [ht.2]) hh.le
      linarith
    exact_mod_cast r
  · have e : (b+t)/h < (⌊(b+a)/h⌋:ℝ)+m+1 := by
      apply (div_lt_iff₀ hh).mpr
      linarith
    have r : ⌊(b+t)/h⌋ < ⌊(b+a)/h⌋ + (m:ℤ) + 1 := by
      exact_mod_cast (Int.floor_le _).trans_lt e
    omega
  · apply Int.le_floor.mpr
    push_cast
    apply (le_div_iff₀ hh).mpr
    linarith

theorem real_test {a K h Z : ℝ} {N : ℕ} {s p S : ℤ → ℝ}
    (hh : 0 < h) (hn : K/h+3 < N) (hz : 0 < Z)
    (hs : ∀ j, s j ∈ Set.Icc (-1:ℝ) 1) (hp : ∀ j, 0 < p j)
    (mon : Monotone S) (hw : Window h N s p S) :
    Test (cdf h Z S) a K (3*h) := by
  intro b
  let j := ⌊(b+a)/h⌋
  let u := s j
  have pos := step_pos u hh
  let H := fun x => (S j + p j * (moment u x / moment u h))/Z
  have hm : Monotone H := by
    intro x y hxy
    dsimp only [H]
    exact div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((moment_strictMono u).monotone hxy) pos.le)
      (hp j).le) _) hz.le
  let d := p j * exp (u*(h-a)) / (Z * moment u h)
  have dp : 0 < d := div_pos (mul_pos (hp j) (exp_pos _)) (mul_pos hz pos)
  refine ⟨u,hs j,H (h-a),d,dp.le,?_⟩
  intro t ht
  have e : H (h-a) + d*moment u t = H (t-a+h) := by
    dsimp only [H,d]
    rw [show t-a+h = h-a+t by ring, moment_add]
    ring
  rw [e]
  obtain ⟨m,mn,l,r,ml,mr⟩ := rounding hh hn ht j rfl
  constructor
  · exact le_trans (div_le_div_of_nonneg_right
      ((mon l).trans (hw j m (by omega)).1) hz.le) (hm ml)
  · exact le_trans (hm mr) (div_le_div_of_nonneg_right
      (((hw j (m+1) mn).2).trans (mon r)) hz.le)

theorem envelope (a K : ℝ) (hk : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : ℝ → ℝ) (R : ℝ), 0 ≤ R ∧ Test F a K δ ∧
      (∀ b, logistic (b-R) ≤ F b) ∧ (∀ b, F b ≤ logistic (b+R)) := by
  let h := δ/3
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (K/h+3)
  have hn' : 0 < (N:ℝ) := by linarith [div_nonneg hk hh.le]
  have npos : 0 < N := by exact_mod_cast hn'
  let C := 1 + exp (-2*h*N)/N
  have c : 1 < C := lt_add_of_pos_right _ (div_pos (exp_pos _) hn')
  let ε := log C / (h*N^2)
  have ep : 0 < ε := div_pos (log_pos c) (by positivity)
  have small : exp (h*N^2*ε) ≤ C := by
    dsimp only [ε]
    rw [mul_div_cancel₀ _ (by positivity),exp_log (by linarith : 0 < C)]
  obtain ⟨M,hM⟩ := exists_nat_gt (2/ε)
  have hM' : 2 ≤ ((M:ℤ):ℝ)*ε := by
    push_cast
    exact ((div_lt_iff₀ ep).mp hM).le
  obtain ⟨z,R,r,lo,hi⟩ := tails h ε M hh ep.le (by omega) hM'
  have win := local_window hh npos ep.le small (slope_range ε) (slope_step ep.le)
    (mass_pos h ε) (mass_step h ε) (accum_step h ε)
  refine ⟨distribution h ε M,R,r,?_,lo,hi⟩
  have test := real_test (a := a) hh hn z (slope_range ε) (mass_pos h ε)
    (accum_mono h ε) win
  rw [show 3*h = δ by dsimp [h]; ring] at test
  exact test

end WindowBridge
#print axioms WindowBridge.rounding
#print axioms WindowBridge.real_test
#print axioms WindowBridge.envelope
