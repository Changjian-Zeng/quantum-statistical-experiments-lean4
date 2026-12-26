import ResidualExistence

noncomputable section
namespace MultipleDecisions
open Matrix

variable {H J K L M : Type} [Fintype H] [Fintype J] [Fintype K] [Fintype L] [Fintype M]
  {A B : Matrix H H ℂ} {U : Matrix H J ℂ} {W : Matrix H K ℂ}
  {V : Matrix H L ℂ} {Z : Matrix H M ℂ} {x : J → ℝ} {y : K → ℝ}
  {u : L → ℝ} {v : M → ℝ}

theorem residual_pair_swap (f : ℝ → ℝ → ℝ) (U : Matrix H J ℂ) (x : J → ℝ)
    (V : Matrix H L ℂ) (u : L → ℝ) :
    residualPair f U x V u = residualPair (fun a b => f b a) V u U x := by
  unfold residualPair
  rw [Finset.sum_comm]
  have e : Vᴴ * U = (Uᴴ * V)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [e,conjTranspose_apply,norm_star]

variable [DecidableEq J] [DecidableEq K] [DecidableEq L] [DecidableEq M]

theorem residual_function_move (ha : A.IsHermitian)
    (hu : A * U = U * diagonal (fun i => (x i : ℂ)))
    (hw : A * W = W * diagonal (fun i => (y i : ℂ))) (g : ℝ → ℝ) :
    diagonal (fun i => (g (x i) : ℂ)) * (Uᴴ * W) =
      (Uᴴ * W) * diagonal (fun i => (g (y i) : ℂ)) := by
  have dh : (diagonal (fun i => (x i : ℂ)))ᴴ = diagonal (fun i => (x i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    simp [h,Ne.symm h]
  have a := congrArg Matrix.conjTranspose hu
  rw [conjTranspose_mul,ha.eq,conjTranspose_mul,dh] at a
  have e : diagonal (fun i => (x i : ℂ)) * (Uᴴ * W) =
      (Uᴴ * W) * diagonal (fun i => (y i : ℂ)) := by
    rw [← Matrix.mul_assoc,← a,Matrix.mul_assoc,hw,Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : (Uᴴ * W) i j = 0
  · rw [h,mul_zero,zero_mul]
  have k := congrArg (fun N => N i j) e
  simp only [diagonal_mul,mul_diagonal] at k
  rw [mul_comm _ (y j : ℂ)] at k
  rw [Complex.ofReal_injective (mul_right_cancel₀ h k),mul_comm]

theorem residual_function_compression (ha : A.IsHermitian) (iu : Uᴴ * U = 1)
    (iw : Wᴴ * W = 1) (p : U * Uᴴ = W * Wᴴ)
    (hu : A * U = U * diagonal (fun i => (x i : ℂ)))
    (hw : A * W = W * diagonal (fun i => (y i : ℂ))) (g : ℝ → ℝ) :
    U * diagonal (fun i => (g (x i) : ℂ)) * Uᴴ =
      W * diagonal (fun i => (g (y i) : ℂ)) * Wᴴ := by
  have a : Uᴴ * W * Wᴴ = Uᴴ := by
    rw [Matrix.mul_assoc,← p,← Matrix.mul_assoc,iu,Matrix.one_mul]
  have b : U * (Uᴴ * W) = W := by
    rw [← Matrix.mul_assoc,p,Matrix.mul_assoc,iw,Matrix.mul_one]
  calc
    _ = U * diagonal (fun i => (g (x i) : ℂ)) * (Uᴴ * W * Wᴴ) := by rw [a]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc U,
      residual_function_move ha hu hw,← Matrix.mul_assoc U,b]

omit [Fintype L] [DecidableEq L] in
theorem residual_pair_diagonal (g : ℝ → ℝ) (U : Matrix H J ℂ) (x : J → ℝ)
    (V : Matrix H L ℂ) (j : L) :
    ∑ i, g (x i) * ‖(Uᴴ * V) i j‖^2 =
    ((Vᴴ * (U * diagonal (fun i => (g (x i) : ℂ)) * Uᴴ) * V) j j).re := by
  let D := diagonal (fun i => (g (x i) : ℂ))
  have p : Vᴴ * (U * D * Uᴴ) * V = (Uᴴ * V)ᴴ * ((D * (Uᴴ * V))) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [p,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold D
  rw [conjTranspose_apply,diagonal_mul,RCLike.star_def,mul_comm ((starRingEnd ℂ) _),mul_assoc,
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [DecidableEq L] in
theorem residual_pair_change_left (ha : A.IsHermitian) (iu : Uᴴ * U = 1)
    (iw : Wᴴ * W = 1) (p : U * Uᴴ = W * Wᴴ)
    (hu : A * U = U * diagonal (fun i => (x i : ℂ)))
    (hw : A * W = W * diagonal (fun i => (y i : ℂ)))
    (f : ℝ → ℝ → ℝ) (V : Matrix H L ℂ) (u : L → ℝ) :
    residualPair f U x V u = residualPair f W y V u := by
  unfold residualPair
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := K))]
  refine Finset.sum_congr rfl fun j _ => ?_
  let g := fun z => f z (u j)
  rw [residual_pair_diagonal g U x V j,residual_pair_diagonal g W y V j,
    residual_function_compression ha iu iw p hu hw]

theorem residual_pair_invariant (ha : A.IsHermitian) (hb : B.IsHermitian)
    (iu : Uᴴ * U = 1) (iw : Wᴴ * W = 1) (iv : Vᴴ * V = 1) (iz : Zᴴ * Z = 1)
    (p : U * Uᴴ = W * Wᴴ) (q : V * Vᴴ = Z * Zᴴ)
    (hu : A * U = U * diagonal (fun i => (x i : ℂ)))
    (hw : A * W = W * diagonal (fun i => (y i : ℂ)))
    (hv : B * V = V * diagonal (fun i => (u i : ℂ)))
    (hz : B * Z = Z * diagonal (fun i => (v i : ℂ))) (f : ℝ → ℝ → ℝ) :
    residualPair f U x V u = residualPair f W y Z v := by
  rw [residual_pair_change_left ha iu iw p hu hw,
    residual_pair_swap f W y V u,residual_pair_swap f W y Z v,
    residual_pair_change_left hb iv iz q hv hz]

end MultipleDecisions
