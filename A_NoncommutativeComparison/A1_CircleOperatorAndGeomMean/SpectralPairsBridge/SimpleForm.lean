import EqualRatios
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

structure Positions (Z : Mat 3) (a b c v : ℂ) : Prop where
  p : Admissible a b c
  sign : 0 ≤ (a-1)*(b-1)
  nv : v ≠ 0
  one : Z 0 0 = v*a
  two : Z 1 1 = v*b
  three : Z 2 2 = v*c
  first : corner Z 0 1 = v^2*(a+b-1)
  next : corner Z 1 2 = v^2*(b+c-1)
  outer : corner Z 2 0 = v^2*(a+c-1)
  total : Z.det = v^3*lastForm a b c

variable {m : ℕ} {A B : Mat m} {X Z : Mat 3} {w : Fin 3 → ℝ}

theorem corner_pos (p : Support A B X w) {i j : Fin 3} (h : i ≠ j) :
    0 < corner (normalized X w) i j := by
  let f := ![i,j]
  have e : Function.Injective f := by
    intro u v he
    fin_cases u <;> fin_cases v <;> first | rfl | exact (h he).elim | exact (h he.symm).elim
  have t := (p.faithful.submatrix e).det_pos
  rw [det_fin_two] at t
  have z (k) : 0 < (w k : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.pos_iff.mpr ⟨inv_pos.mpr (p.positive _),rfl⟩
  have q : corner (normalized X w) i j =
      (w i : ℂ)⁻¹ * (w j : ℂ)⁻¹ * corner X i j := by
    simp only [corner,normalized,diagonal_mul]
    ring
  rw [q]
  exact mul_pos (mul_pos (z i) (z j)) t

theorem diagonal_forbidden (p : Support A B X w) (nc : ¬ Commute X (diagReal w))
    (t : Fin 3 → ℂ) (v : ℂ)
    (z : ∀ i j, i ≠ j → normalized X w i j * normalized X w j i = v^2*(t i-1)*(t j-1))
    (r : ∀ i j, i ≠ j → t i = 1 ∨ t j = 1) : False := by
  apply nc
  unfold Commute SemiconjBy
  ext i j
  rw [diagReal,mul_diagonal,diagonal_mul]
  by_cases e : i = j
  · subst j
    exact mul_comm _ _
  have m := z i j e
  have z0 (k) := inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.positive k).ne')
  have u : X i j = 0 := by
    rcases r i j e with s|s <;>
      simp [normalized,diagonal_mul,s,z0,← p.faithful.isHermitian.apply j i] at m <;>
      exact m
  simp [u]

theorem positions_from_rank {v : ℝ} (p : Support A B X w)
    (nc : ¬ Commute X (diagReal w)) (hv : 0 < v)
    (x y : Fin 3 → ℂ) (h : ∀ i j, normalized X w i j =
      (if i = j then (v : ℂ) else 0) + x i*y j) :
    ∃ a b c, Positions (normalized X w) a b c v := by
  let t (i) := 1 + x i*y i/(v:ℂ)
  have nz : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have pv : 0 < (v:ℂ) := Complex.pos_iff.mpr ⟨hv,rfl⟩
  have s (i) : 0 < (w i : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.pos_iff.mpr ⟨inv_pos.mpr (p.positive _),rfl⟩
  have d (i) : normalized X w i i = (v:ℂ)*t i := by
    simp [h,t]
    field_simp
  have z (i j) (e : i ≠ j) :
      normalized X w i j * normalized X w j i = (v:ℂ)^2 * (t i-1)*(t j-1) := by
    simp [h,t,e,e.symm]
    field_simp
  have c (i j) (e : i ≠ j) : corner (normalized X w) i j = (v:ℂ)^2*(t i+t j-1) := by
    rw [corner,d,d,z i j e]
    ring
  have k : (normalized X w).det = (v:ℂ)^3*lastForm (t 0) (t 1) (t 2) := by
    rw [det_fin_three]
    simp [h,t,lastForm]
    field_simp
    ring
  have pt (i) : 0 < t i := by
    apply (mul_pos_iff_of_pos_left pv).mp
    rw [← d,normalized,diagonal_mul]
    exact mul_pos (s i) p.faithful.diag_pos
  have cp (i j) (e : i ≠ j) : 0 < (t i+t j-1).re := by
    have l := corner_pos p e
    rw [c i j e] at l
    exact (Complex.pos_iff.mp ((mul_pos_iff_of_pos_left (pow_pos pv 2)).mp l)).1
  have dp := (block_nonzero p).2
  rw [k] at dp
  have non (i) := Complex.pos_iff.mp (pt i)
  refine ⟨t 0,t 1,t 2,?_,?_,nz,d 0,d 1,d 2,c 0 1 (by decide),c 1 2 (by decide),
    (c 2 0 (by decide)).trans (by rw [add_comm]),k⟩
  · refine ⟨(non 0).1,(non 1).1,(non 2).1,cp 0 1 (by decide),cp 1 2 (by decide),
      (Complex.pos_iff.mp ((mul_pos_iff_of_pos_left (pow_pos pv 3)).mp dp)).1,
      (non 0).2.symm,(non 1).2.symm,(non 2).2.symm,?_,?_,?_⟩
    all_goals
      intro r u
      apply diagonal_forbidden p nc t v z
      intro i j ne
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact Or.inl r | exact Or.inl u | exact Or.inr r | exact Or.inr u
  · have zz := z 0 1 (by decide)
    rw [mul_assoc] at zz
    have v0 : 0 ≤ X 0 1 * X 1 0 := by
      rw [← p.faithful.isHermitian.apply 1 0,RCLike.star_def,Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _,rfl⟩
    have pv0 : 0 ≤ ((v:ℂ)^2)⁻¹ := by
      rw [← inv_pow, ← Complex.ofReal_inv]
      exact pow_nonneg (Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hv).le,rfl⟩) _
    rw [← inv_mul_cancel_left₀ (pow_ne_zero 2 nz) ((t 0-1)*(t 1-1)), ← zz]
    apply mul_nonneg pv0
    simp only [normalized,diagonal_mul]
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_pos (s 0) (s 1)).le v0

end SpectralPairs
