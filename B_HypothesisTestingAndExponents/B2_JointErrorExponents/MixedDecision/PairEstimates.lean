import JointRegion

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Filter Real
open scoped ComplexOrder MatrixOrder

def harmonic (a b : ℝ) := a*b/(a+b)

theorem harmonic_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℂ) :
    harmonic a b * ‖x+y‖^2 ≤ b*‖x‖^2 + a*‖y‖^2 := by
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
    (show 0 ≤ harmonic a b by unfold harmonic; positivity)).trans ?_
  rw [harmonic,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b*‖x‖ - a*‖y‖)]

theorem harmonic_increment {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    harmonic (a+d) b - harmonic a b ≤ harmonic d b := by
  rcases hb.eq_or_lt with h|h
  · simp [← h,harmonic]
  have p : 0 < a + d + b := by positivity
  have q : 0 < a + b := by positivity
  have r : 0 < d + b := by positivity
  unfold harmonic
  field_simp
  nlinarith [show 0 ≤ a*b*d*(a+d+2*b) by positivity]

theorem minimum_increment (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    min (a+d) b - min a b ≤ min d b := by
  simp only [min_def]
  split_ifs <;> linarith

theorem gram_lower {H E δ : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E) (hd : 0 ≤ δ)
    (h : H ≤ √(H*E) + δ*E) : (1-2*δ)*H ≤ E := by
  have t : √(H*E) ≤ (H+E)/2 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg (H-E)])
  rcases le_total E H with v|v
  · nlinarith [mul_le_mul_of_nonneg_left v hd]
  · nlinarith [mul_nonneg hd hH]

theorem gram_upper {H L δ : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ δ) (hs : δ ≤ 1/4)
    (h : (1-2*δ)^2*L ≤ H) : L ≤ (1+16*δ)*H := by
  have p : 1 ≤ (1-2*δ)^2*(1+16*δ) := by
    have t : 0 ≤ δ*(1-4*δ)*(3-4*δ) := by
      exact mul_nonneg (mul_nonneg hd (by linarith)) (by linarith)
    nlinarith [sq_nonneg δ]
  apply le_of_mul_le_mul_left _ (show 0 < (1-2*δ)^2 from sq_pos_of_pos (by linarith))
  rw [← mul_assoc]
  exact h.trans (le_mul_of_one_le_left hH p)

variable {I H K : Type} [Fintype I] [LinearOrder I] [Nonempty I] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K] {X : I → Mat H} {Y : I → Mat K}

structure Split (X : I → Mat H) (w : I → ℝ) (d : ℝ) where
  shared : ℝ
  singleTerm : ℝ
  delta : ℝ
  tail : ℝ
  small : delta ≤ 1/4
  nonneg : 0 ≤ delta
  positive : 0 ≤ singleTerm
  pair : |pairSum X w - (shared + singleTerm)| ≤ tail
  lower : ∀ M : Test I H, ∃ E : ℝ, 0 ≤ E ∧ singleTerm ≤ √(singleTerm*E) + delta*E ∧
    shared + E ≤ weighted w (error X M) + tail
  upper : ∃ (M : Test I H) (L : ℝ), (1-2*delta)^2 * L ≤ singleTerm ∧
    weighted w (error X M) ≤ shared + L + tail
  bound : 16 * delta * singleTerm + 2 * tail ≤ d

theorem split_bound (hx : ∀ i, IsQuantumState (X i)) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) {d : ℝ} (s : Split X w d) :
    |optimum (weighted w) (error X) - pairSum X w| ≤ d := by
  have : Nonempty (Test I H) := test_exists
  obtain ⟨a,b⟩ := abs_le.mp s.pair
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    apply le_ciInf
    intro M
    obtain ⟨E,hE,h,g⟩ := s.lower M
    linarith [gram_lower s.positive hE s.nonneg h,s.bound,mul_nonneg s.nonneg s.positive]
  obtain ⟨M,L,h,g⟩ := s.upper
  linarith [opt_le (weighted_agg hw) (error_nonneg hx) M,
    gram_upper s.positive s.nonneg s.small h,s.bound]

def copies (X : I → Mat H) (n : ℕ) := fun i => tensorPowerMat (X i) n

def validSource (X : I → Mat H) :=
  2 ≤ Fintype.card I ∧ Function.Injective X ∧ ∀ i, IsFaithfulState (X i)

omit [Nonempty I] [LinearOrder I] in
theorem valid_copies (h : validSource X) (n : ℕ) (i : I) : IsQuantumState (copies X n i) :=
  tensorPowerMat_isQuantumState (h.2.2 i).isQuantumState n

theorem relative_errors (h : validSource X) {c : ℝ} (w : ℕ → I → ℝ)
    (hw : ∀ n i, 0 < w n i)
    (s : ∀ᶠ n : ℕ in atTop, Nonempty (Split (copies X n) (w n)
      (exp (-c*n) * pairSum (copies X n) (w n)))) :
    ∀ᶠ n : ℕ in atTop, |optimum (weighted (w n)) (error (copies X n)) -
      pairSum (copies X n) (w n)| ≤ exp (-c*n) * pairSum (copies X n) (w n) := by
  filter_upwards [s] with n hn
  exact split_bound (valid_copies h n) (fun i => (hw n i).le) hn.some

theorem uniform_errors (h : validSource X) {C c : ℝ}
    (s : ∀ᶠ n : ℕ in atTop, ∀ w, prior w →
      Nonempty (Split (copies X n) w (exp (-(C+c)*n)))) :
    ∀ᶠ n : ℕ in atTop, additive (copies X n) (exp (-(C+c)*n)) := by
  filter_upwards [s] with n hn w hw
  exact split_bound (valid_copies h n) hw.1 (hn w hw).some

theorem exponential_transfer (h : validSource X) {C c : ℝ} (hc : 0 < c)
    (s : ∀ᶠ n : ℕ in atTop, ∀ w, prior w →
      Nonempty (Split (copies X n) w (exp (-(C+c)*n)))) :
    ∃ r : ℝ, C < r ∧ ∀ᶠ n : ℕ in atTop,
      (shift (error (copies X n)) (aggregate (copies X n)) (exp (-r*n)) ∧
       shift (aggregate (copies X n)) (error (copies X n)) (exp (-r*n))) ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (K : Type) [Fintype K] [DecidableEq K]
        (Y : I → Mat K) (hy : ∀ i, IsQuantumState (Y i)),
        pairPeak (copies X n) - optimum worst (error Y) - exp (-r*n) ≤
          optimum worst (sim (valid_copies h n) hy k) ∧
        optimum worst (sim (valid_copies h n) hy k) ≤ pairPeak (copies X n) + exp (-r*n) := by
  refine ⟨C+c,by linarith,?_⟩
  filter_upwards [uniform_errors h s] with n hn
  exact ⟨(additive_iff (valid_copies h n)).mp hn,
    fun _ hk _ _ _ _ hy => common_bounds (valid_copies h n) hy hk hn⟩

end MultipleDecisions
