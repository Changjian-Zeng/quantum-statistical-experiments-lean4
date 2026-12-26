import RankChange
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {A B : Mat m} {X Z : Mat 3} {w : Fin 3 → ℝ}

theorem block_nonzero (p : Support A B X w) :
    corner (normalized X w) 0 1 ≠ 0 ∧ 0 < (normalized X w).det := by
  have a := p.faithful.submatrix (Fin.castSucc_injective 2)
  have b : corner X 0 1 ≠ 0 := by
    have t := a.det_pos.ne'
    rw [det_fin_two] at t
    exact t
  constructor
  · have f : corner (normalized X w) 0 1 =
        (w 0 : ℂ)⁻¹ * (w 1 : ℂ)⁻¹ * corner X 0 1 := by
      simp only [corner,normalized,diagonal_mul]
      ring
    rw [f]
    exact mul_ne_zero (mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.positive _).ne'))
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.positive _).ne'))) b
  · rw [normalized,det_mul,det_diagonal]
    exact mul_pos (Finset.prod_pos (fun i _ => by
      rw [← Complex.ofReal_inv]
      exact Complex.pos_iff.mpr ⟨inv_pos.mpr (p.positive _),rfl⟩)) p.faithful.det_pos

theorem off_nonzero (p : Support A B X w) (e : w 0 = w 1)
    (hne : ¬ Commute X (diagReal w)) :
    normalized X w 0 2 * normalized X w 2 0 + normalized X w 1 2 * normalized X w 2 1 ≠ 0 := by
  have f : X 0 2 ≠ 0 ∨ X 1 2 ≠ 0 := by
    by_contra! h
    apply hne
    have u := (p.faithful.isHermitian.apply 2 0).symm
    have v := (p.faithful.isHermitian.apply 2 1).symm
    unfold Commute SemiconjBy
    ext i j
    rw [diagReal,mul_diagonal,diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [u,v,h.1,h.2,e,mul_comm] <;> ring
  have t : X 0 2 * X 2 0 + X 1 2 * X 2 1 ≠ 0 := by
    rw [← p.faithful.isHermitian.apply 2 0, ← p.faithful.isHermitian.apply 2 1,
      RCLike.star_def,Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add]
    apply Complex.ofReal_ne_zero.mpr
    rcases f with a|a
    · exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr a) (Complex.normSq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr a)).ne'
  have f (i) := inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.positive i).ne')
  simp only [normalized,diagonal_mul, ← e]
  convert mul_ne_zero (mul_ne_zero (f 0) (f 2)) t using 1
  ring

theorem arrow_from_rank {v : ℝ} (p : Support A B X w) (e : w 0 = w 1)
    (hne : ¬ Commute X (diagReal w)) (hv : 0 < v)
    (x y : Fin 3 → ℂ) (h : ∀ i j, normalized X w i j =
      (if i = j then (v : ℂ) else 0) + x i*y j) :
    ∃ a b, ArrowData (normalized X w) a b v := by
  let a := 1 + (x 0*y 0+x 1*y 1)/(v : ℂ)
  let b := 1 + x 2*y 2/(v : ℂ)
  have nz : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have f : corner (normalized X w) 0 1 = (v : ℂ)^2*a := by
    simp [corner,h,a]
    field_simp
    ring
  have d : (normalized X w).det = (v : ℂ)^3*(a+b-1) := by
    rw [det_fin_three]
    simp [h,a,b]
    field_simp
    ring
  have s := block_nonzero p
  rw [f,d] at s
  have t : (v : ℂ)^2 * (a-1) * (b-1) ≠ 0 := by
    convert off_nonzero p e hne using 1
    simp [a,b,h]
    field_simp
  refine ⟨a,b,?_,?_,f,?_,d,nz,right_ne_zero_of_mul s.1,?_,
    right_ne_zero_of_mul s.2.ne',?_,?_⟩
  · simp [h,a]
    field_simp
    ring
  · simp [h,b]
    field_simp
  · simp [corner,h,a,b]
    field_simp
    ring
  · intro q
    have r := s.2
    rw [q,zero_sub,mul_neg_one] at r
    exact (not_lt_of_ge (neg_nonpos.mpr (pow_nonneg
      (show 0 ≤ (v : ℂ) from (Complex.pos_iff.mpr ⟨hv,rfl⟩).le) 3))) r
  · intro q
    simp [q] at t
  · intro q
    simp [q] at t

theorem one_exception (g : Fin 3 → ℝ) (hne : ¬ Function.Injective g) :
    ∃ u v : Fin 3, ∀ i, i ≠ u → g i = g v := by
  unfold Function.Injective at hne
  push Not at hne
  obtain ⟨i,j,hij,ne⟩ := hne
  fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  · use 2,0
    intro a h
    fin_cases a <;> first | rfl | exact hij.symm | exact (h rfl).elim
  · use 1,0
    intro a h
    fin_cases a <;> first | rfl | exact hij.symm | exact (h rfl).elim
  · use 2,0
    intro a h
    fin_cases a <;> first | rfl | exact hij | exact (h rfl).elim
  · use 0,1
    intro a h
    fin_cases a <;> first | rfl | exact hij.symm | exact (h rfl).elim
  · use 1,0
    intro a h
    fin_cases a <;> first | rfl | exact hij | exact (h rfl).elim
  · use 0,1
    intro a h
    fin_cases a <;> first | rfl | exact hij | exact (h rfl).elim

theorem repeated_separation (p : Support A B X w) (e : w 0 = w 1) (ne : w 2 ≠ w 0)
    (h : ¬ Commute X (diagReal w)) : SeparateThree X w := by
  by_cases s : Function.Injective (rootsAt p 0)
  · exact simple_test p s
  obtain ⟨u,i,g⟩ := one_exception _ s
  obtain ⟨x,y,f⟩ := split_rank p u g
  obtain ⟨a,b,t⟩ := arrow_from_rank p e h
    (show 0 < rootsAt p 0 i from (scaled_pos p 0).eigenvalues_pos i) x y f
  exact dual_separation t p.positive e ne

end SpectralPairs
