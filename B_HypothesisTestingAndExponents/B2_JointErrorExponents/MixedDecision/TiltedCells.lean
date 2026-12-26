import SpectralCells
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem twice_harmonic {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y ≤ 2 * harmonic x y := by
  rw [harmonic, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total x y with a|a
  · rw [min_eq_left a]; nlinarith
  · rw [min_eq_right a]; nlinarith

omit [DecidableEq H] in
theorem cell_window {U V : Mat H} {a b : H → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {s d t : ℝ} (l : 0 < s) (r : s < 1) (hd : 0 < d) (ht : 0 ≤ t) :
    cellSum U V a b (fun x y => meanCell x y s) ≤ exp t * (2 * cellSum U V a b harmonic) +
      exp (-d*t) * cellSum U V a b (fun x y => meanCell x y (s+d)) +
      exp (-d*t) * cellSum U V a b (fun x y => meanCell x y (s-d)) := by
  simp only [cellSum, Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have w := point_window (ha i) (hb j) l r hd ht
  have k := mul_le_mul_of_nonneg_left (twice_harmonic (ha i) (hb j)) (exp_pos t).le
  have a := w.trans (add_le_add (add_le_add k le_rfl) le_rfl)
  simp only [← mul_assoc,← add_mul]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right a
    (sq_nonneg ‖(Uᴴ*V) i j‖)

theorem quantum_window (ha : A.PosDef) (hb : B.PosDef)
    {s ε d : ℝ} (l : 0 < s) (r : s < 1) (he : 0 < ε) (hd : 0 < d) (n : ℕ) :
    let f := quantumMoment ha.isHermitian hb.isHermitian
    f s ^ n ≤ exp (ε*n) * (2 * wordCells ha hb n harmonic) +
      (exp (-d*ε) * f (s+d)) ^ n + (exp (-d*ε) * f (s-d)) ^ n := by
  have h : exp (-d*ε) ^ n = exp (-d*(ε*n)) := by
    rw [← exp_nat_mul]; congr 1; ring
  dsimp only
  rw [mul_pow,mul_pow,h,word_moment_cells ha hb,word_moment_cells ha hb,word_moment_cells ha hb]
  exact cell_window (fun x => Finset.prod_pos fun i _ => ha.eigenvalues_pos (x i))
    (fun x => Finset.prod_pos fun i _ => hb.eigenvalues_pos (x i)) l r hd (by positivity)

theorem quantum_differentiable (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    DifferentiableAt ℝ (quantumMoment ha.isHermitian hb.isHermitian) s := by
  rw [show quantumMoment ha.isHermitian hb.isHermitian =
      fun s => cellSum ha.isHermitian.eigenvectorUnitary.val hb.isHermitian.eigenvectorUnitary.val
        ha.isHermitian.eigenvalues hb.isHermitian.eigenvalues (fun x y => meanCell x y s)
      from funext (moment_cells ha hb)]
  unfold cellSum meanCell
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((differentiableAt_const _ |>.rpow differentiableAt_id (ha.eigenvalues_pos i).ne').mul
    ((differentiableAt_const _).rpow ((differentiableAt_const _).sub differentiableAt_id)
      (hb.eigenvalues_pos j).ne')).mul (differentiableAt_const _)

theorem smooth_shifts {f : ℝ → ℝ} {s ε : ℝ}
    (hs : 0 < s) (hs' : s < 1) (he : 0 < ε) (hd : DifferentiableAt ℝ f s)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, f s ≤ f t) (hp : 0 < f s) :
    ∃ d > 0, exp (-d*ε) * f (s+d) < f s ∧ exp (-d*ε) * f (s-d) < f s := by
  have localMin : IsLocalMin f s :=
    Filter.eventually_of_mem (Icc_mem_nhds hs hs') (fun t h => hm t h)
  have hz := hd.hasDerivAt
  rw [localMin.deriv_eq_zero] at hz
  have z1 : HasDerivAt (fun x => f (s+x)) 0 0 := by
    have g : HasDerivAt (fun x => s + x) 1 (0:ℝ) := (hasDerivAt_id' _).const_add _
    have z : HasDerivAt f 0 (s+0) := by simpa using hz
    simpa [Function.comp_def] using z.comp 0 g
  have z2 : HasDerivAt (fun x => f (s-x)) 0 0 := by
    have g : HasDerivAt (fun x => s - x) (-1) (0:ℝ) := (hasDerivAt_id' _).const_sub _
    have z : HasDerivAt f 0 (s-0) := by simpa using hz
    simpa [Function.comp_def] using z.comp 0 g
  have e1 := near_zero z1 (by simpa using hp) he
  have e2 := near_zero z2 (by simpa using hp) he
  simp only [add_zero,sub_zero] at e1 e2
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and (e1.and e2)).exists

theorem harmonic_exponent (ha : IsFaithfulState A) (hb : IsFaithfulState B)
    {s ε C : ℝ} (l : 0 < s) (r : s < 1) (he : 0 < ε)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, quantumMoment ha.1.isHermitian hb.1.isHermitian s ≤
      quantumMoment ha.1.isHermitian hb.1.isHermitian t)
    (hc : exp (-C) ≤ quantumMoment ha.1.isHermitian hb.1.isHermitian s) :
    ∀ᶠ n : ℕ in atTop, exp (-(C+ε)*n) / 4 ≤ wordCells ha.1 hb.1 n harmonic := by
  obtain ⟨d,hd,a,b⟩ := smooth_shifts l r he (quantum_differentiable ha.1 hb.1 s) hm
    (moment_pos ha hb _)
  have nn (t) : 0 ≤ exp (-d*ε) * quantumMoment ha.1.isHermitian hb.1.isHermitian t :=
    mul_nonneg (exp_pos _).le (moment_pos ha hb _).le
  filter_upwards [powers_small (nn _) a,powers_small (nn _) b] with n hl hr
  have e := quantum_window ha.1 hb.1 l r he hd n
  dsimp only at e
  have h := pow_le_pow_left₀ (exp_pos _).le hc n
  apply le_of_mul_le_mul_left _ (exp_pos (ε * n))
  rw [← mul_div_assoc,← exp_add,show ε * n + -(C+ε) * n = (n:ℝ)*(-C) by ring,exp_nat_mul]
  linarith

end MultipleDecisions
