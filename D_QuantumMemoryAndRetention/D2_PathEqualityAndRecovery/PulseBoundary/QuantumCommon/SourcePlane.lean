import QuantumCommon.SourceDual

/-! A single supporting plane for all moving endpoints above a fixed pair of thresholds. -/
noncomputable section
namespace QuantumCommon
open Real

def sourceDualHeight (m : ℕ) (p q r a b e μ H t u : ℝ) :=
  H*exp (μ*(a*t+b*u-m*sourceLine p q r a b e+(a+b)*log (√(π/8)/√(r/4))))

def sourcePlane (F : ℕ → ℕ → ℕ → ℝ) (m : ℕ) (p q g t u ℓ e μ H : ℝ) : Prop :=
  ∀ j : Fin (m/2+1),
    let i := targetReach p m j t
    let l := targetReach q m j u
    0 ≤ i → 0 ≤ l →
    (1+1/(2*g))*F (m-2*j.val) ⌊i⌋₊ ⌊l⌋₊ ≤ H*exp (μ*(ℓ*i+l-e*((m-2*j.val:ℕ):ℝ)))

def sourceCorner (F : ℕ → ℕ → ℕ → ℝ) (m : ℕ) (p q t u g : ℝ)
    (j : Fin (m/2+1)) (J : ℝ) : Prop :=
  let i := targetReach p m j t
  let l := targetReach q m j u
  0 ≤ i → 0 ≤ l →
    (1+1/(2*g))*F (m-2*j.val) ⌊i⌋₊ ⌊l⌋₊ ≤ J

def sourceCorners (F : ℕ → ℕ → ℕ → ℝ) (m : ℕ)
    (p q t u d J δ κ α γ B g : ℝ) (R N : ℕ) : Prop :=
  (∀ j, sourceCorner F m p q (t+R) (u+R) g j J) ∧
  (∀ j, sourceCorner F m p q (t-d) (u+R) g j δ) ∧
    ∀ l < N+1, ∀ k < N+1, R+1 ≤ l ∨ R+1 ≤ k → ∃ z : ℝ,
      ∀ j, sourceCorner F m p q (t+l) (u+k) g j
        (κ * exp (α*((l:ℝ)+k)) * sourceGaussian γ B z j)

variable {m R N : ℕ} {p q g t u d J δ κ α γ w r a b e ℓ μ H : ℝ}

theorem source_dual_shift (m : ℕ) (p q r a b e μ H t u v z : ℝ) :
    sourceDualHeight m p q r a b e μ H (t+v) (u+z) =
      sourceDualHeight m p q r a b e μ H t u * exp (μ*(a*v+b*z)) := by
  rw [sourceDualHeight, sourceDualHeight, mul_assoc H, ← exp_add]
  congr 2
  ring

set_option maxHeartbeats 800000 in
theorem source_plane_transfer (F : ℕ → ℕ → ℕ → ℝ) (hm : 0 < m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e)
    (hμ : 0 < μ) (hw : 0 < w) (hγ : μ*(a+b)*w = γ) (hH : 0 ≤ H)
    (hd : 0 ≤ d) (hR : R ≤ N) (hα : μ*a ≤ α) (hβ : μ*b ≤ α)
    (hcen : sourceDualHeight m p q r a b e μ H t u * exp (μ*((a+b)*R)) ≤ J)
    (hlo : sourceDualHeight m p q r a b e μ H t u * exp (μ*(b*R-a*d)) ≤ δ)
    (hhi : sourceDualHeight m p q r a b e μ H t u ≤ κ)
    (hplane : ∀ t' ∈ Set.Icc (t-d) (t+N), ∀ u' ∈ Set.Icc u (u+N),
      sourcePlane F m p q g t' u' ℓ e μ H) :
    sourceCorners F m p q t u d J δ κ α γ √((m:ℝ)*w) g R N := by
  have hh (t' : ℝ) (ht : t' ∈ Set.Icc (t-d) (t+N))
      (u' : ℝ) (hu : u' ∈ Set.Icc u (u+N)) (j : Fin (m/2+1)) :
      sourceCorner F m p q t' u' g j
        (sourceDualHeight m p q r a b e μ H t' u' *
          sourceGaussian γ √((m:ℝ)*w) (m*r) j) := by
    dsimp [sourceCorner]
    intro hi hl
    exact source_dual_reach j hm hp hp' hq hq' hr hr' ha hb hx hy hz hμ hw hγ hH
      (hplane t' ht u' hu j hi hl)
  have hG (j : Fin (m/2+1)) := source_gaussian_mem (m*r) √((m:ℝ)*w) j
    (show 0 ≤ γ by rw [← hγ]; positivity)
  have hP (t' u' : ℝ) : 0 ≤ sourceDualHeight m p q r a b e μ H t' u' :=
    mul_nonneg hH (exp_pos _).le
  have hN : (R:ℝ) ≤ N := Nat.cast_le.mpr hR
  have hu : u+R ∈ Set.Icc u (u+N) :=
    ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),add_le_add le_rfl hN⟩
  refine ⟨?_,?_,?_⟩
  · intro j hi hl
    have ht : t+R ∈ Set.Icc (t-d) (t+N) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) R],add_le_add le_rfl hN⟩
    refine (hh _ ht _ hu j hi hl).trans
      ((mul_le_of_le_one_right (hP _ _) (hG j).2).trans ?_)
    rw [source_dual_shift, ← add_mul]
    exact hcen
  · intro j hi hl
    have ht : t-d ∈ Set.Icc (t-d) (t+N) :=
      ⟨le_rfl,by linarith [Nat.cast_nonneg (α := ℝ) N]⟩
    refine (hh _ ht _ hu j hi hl).trans
      ((mul_le_of_le_one_right (hP _ _) (hG j).2).trans ?_)
    rw [sub_eq_add_neg, source_dual_shift, show a*(-d)+b*R = b*R-a*d by ring]
    exact hlo
  · intro l hl k hk _
    refine ⟨m*r,?_⟩
    intro j hi hz'
    have ht : t+l ∈ Set.Icc (t-d) (t+N) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) l],add_le_add le_rfl
        (Nat.cast_le.mpr (Nat.le_of_lt_succ hl))⟩
    have hv : u+k ∈ Set.Icc u (u+N) :=
      ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),add_le_add le_rfl
        (Nat.cast_le.mpr (Nat.le_of_lt_succ hk))⟩
    refine (hh _ ht _ hv j hi hz').trans (mul_le_mul_of_nonneg_right ?_ (hG j).1)
    rw [source_dual_shift]
    refine mul_le_mul hhi (Real.exp_le_exp.mpr ?_) (exp_pos _).le ((hP _ _).trans hhi)
    linarith only [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) l),
      mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) k)]

end QuantumCommon
