import ResidualCross

noncomputable section
namespace MultipleDecisions
open Matrix Real

def residualHarmonic (x y : ℝ) := x * y / (x+y)

theorem residual_harmonic_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ residualHarmonic x y ∧ residualHarmonic x y ≤ min x y := by
  unfold residualHarmonic
  refine ⟨by positivity,?_⟩
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h,div_zero]
    exact le_min hx hy
  exact le_min ((div_le_iff₀ h).2 (by nlinarith [sq_nonneg x]))
    ((div_le_iff₀ h).2 (by nlinarith [sq_nonneg y]))

variable {H J K L M : Type} [Fintype H] [Fintype J] [Fintype K] [Fintype L] [Fintype M]

def residualPair (f : ℝ → ℝ → ℝ) (U : Matrix H J ℂ) (x : J → ℝ)
    (W : Matrix H K ℂ) (y : K → ℝ) : ℝ :=
  ∑ i, ∑ j, f (x i) (y j) * ‖(Uᴴ * W) i j‖ ^ 2

theorem residual_pair_bound {f : ℝ → ℝ → ℝ} {x : J → ℝ} {y : K → ℝ}
    {a : ℝ} (U : Matrix H J ℂ) (W : Matrix H K ℂ)
    (h : ∀ i j, 0 ≤ f (x i) (y j) ∧ f (x i) (y j) ≤ a) :
    0 ≤ residualPair f U x W y ∧
      residualPair f U x W y ≤ a * ((U * Uᴴ) * (W * Wᴴ)).trace.re := by
  have g : ((U * Uᴴ) * (W * Wᴴ)).trace.re = ∑ i, ∑ j, ‖(Uᴴ * W) i j‖ ^ 2 := by
    rw [← frame_hs_sum,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc (Wᴴ * U),
      trace_mul_comm _ W,trace_mul_comm (U * Uᴴ)]
    simp only [Matrix.mul_assoc]

  unfold residualPair
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (h i j).1 (sq_nonneg _)
  rw [g,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j).2 (sq_nonneg _)

def residualCat (U : Matrix H J ℂ) (X : Matrix H K ℂ) : Matrix H (J ⊕ K) ℂ :=
  Matrix.of fun i => Sum.elim (U i) (X i)

theorem residual_pair_split (f : ℝ → ℝ → ℝ)
    (U : Matrix H J ℂ) (X : Matrix H K ℂ) (W : Matrix H L ℂ) (Y : Matrix H M ℂ)
    (x : J → ℝ) (u : K → ℝ) (y : L → ℝ) (v : M → ℝ) :
    residualPair f (residualCat U X) (Sum.elim x u) (residualCat W Y) (Sum.elim y v) =
      residualPair f U x W y + residualPair f U x Y v +
      residualPair f X u W y + residualPair f X u Y v := by
  simp only [residualPair,Fintype.sum_sum_type,Finset.sum_add_distrib,
    Matrix.mul_apply,conjTranspose_apply,residualCat,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  ring

variable [DecidableEq J] [DecidableEq K] [DecidableEq L] [DecidableEq M]
  {A B T P S Q : Matrix H H ℂ} {a b : ℝ}

structure ResidualBasis (J K : Type) [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (A T P : Matrix H H ℂ) (a : ℝ) where
  split : FrameResidual T P
  common : Matrix H J ℂ
  rest : Matrix H K ℂ
  x : J → ℝ
  u : K → ℝ
  common_iso : commonᴴ * common = 1
  rest_iso : restᴴ * rest = 1
  common_range : common * commonᴴ = P
  rest_range : rest * restᴴ = T-P
  common_spec : A * common = common * diagonal (fun i => (x i : ℂ))
  rest_spec : A * rest = rest * diagonal (fun i => (u i : ℂ))
  x_nonneg : ∀ i, 0 ≤ x i
  u_nonneg : ∀ i, 0 ≤ u i
  x_cap : ∀ i, x i ≤ a
  cap_nonneg : 0 ≤ a

def residualLoss (f : ℝ → ℝ → ℝ) (r : ResidualBasis J K A T P a)
    (s : ResidualBasis L M B S Q b) : ℝ :=
  residualPair f (residualCat r.common r.rest) (Sum.elim r.x r.u)
    (residualCat s.common s.rest) (Sum.elim s.x s.u) -
  residualPair f r.rest r.u s.rest s.u

theorem residual_loss_bound {f : ℝ → ℝ → ℝ}
    (hf : ∀ {x y}, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ min x y)
    (r : ResidualBasis J K A T P a) (s : ResidualBasis L M B S Q b) :
    0 ≤ residualLoss f r s ∧ residualLoss f r s ≤
      a * (P*S).trace.re + b * (T*Q).trace.re := by
  have p := residual_pair_bound (f := f) (x := r.x) (y := s.x) (a := a)
    r.common s.common (fun i j => by
      obtain ⟨h,l⟩ := hf (r.x_nonneg i) (s.x_nonneg j)
      exact ⟨h,l.trans ((min_le_left _ _).trans (r.x_cap i))⟩)
  have q := residual_pair_bound (f := f) (x := r.x) (y := s.u) (a := a)
    r.common s.rest (fun i j => by
      obtain ⟨h,l⟩ := hf (r.x_nonneg i) (s.u_nonneg j)
      exact ⟨h,l.trans ((min_le_left _ _).trans (r.x_cap i))⟩)
  have d := residual_pair_bound (f := f) (x := r.u) (y := s.x) (a := b)
    r.rest s.common (fun i j => by
      obtain ⟨h,l⟩ := hf (r.u_nonneg i) (s.x_nonneg j)
      exact ⟨h,l.trans ((min_le_right _ _).trans (s.x_cap j))⟩)
  rw [r.common_range,s.common_range] at p
  rw [r.common_range,s.rest_range,Matrix.mul_sub,trace_sub,Complex.sub_re] at q
  rw [r.rest_range,s.common_range,Matrix.sub_mul,trace_sub,Complex.sub_re] at d
  rw [residualLoss,residual_pair_split,add_sub_cancel_right]
  refine ⟨add_nonneg (add_nonneg p.1 q.1) d.1,?_⟩
  have h := mul_nonneg s.cap_nonneg (r.split.common.cross_nonneg s.split.common)
  exact (add_le_add (add_le_add p.2 q.2) d.2).trans (by linarith only [h])

end MultipleDecisions
