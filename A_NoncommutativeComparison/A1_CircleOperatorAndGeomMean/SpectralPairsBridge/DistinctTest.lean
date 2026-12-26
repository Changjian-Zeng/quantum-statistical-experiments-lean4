import SimpleForm
noncomputable section
namespace SpectralPairs
open Filter Matrix
open scoped MatrixOrder ComplexOrder

variable {m d k : ℕ} {A B : Mat m} {C D : Mat d} {X Z : Mat 3}
    {Y : Mat k} {w : Fin 3 → ℝ} {c' : Fin k → ℝ} {a b c v : ℂ}

theorem gap_line (p : Positions Z a b c v) (hw : ∀ i, 0 < w i) (i k : Fin 3)
    (e : ∀ j, gap Z w i k j = 0) :
    ZeroLine a b c (w 1/w 0) (w 2/w 1) (w k/w i) := by
  intro j
  let f := fun i => (w i : ℂ)^j
  have nz (l) : f l ≠ 0 := pow_ne_zero j (Complex.ofReal_ne_zero.mpr (hw _).ne')
  let t := f 1/f 0
  let r := f 2/f 1
  let q := f k/f i
  let V := f 0*v
  let W := twist Z (fun l => (w l : ℂ)) j
  have a1 : f 1 = f 0 * t := (mul_div_cancel₀ _ (nz 0)).symm
  have a2 : f 2 = f 0 * t * r := by rw [← a1]; exact (mul_div_cancel₀ _ (nz 1)).symm
  have hT : W.trace = V * firstForm a b c t r := by
    simp only [W,trace_fin_three,twist,diagonal_mul,p.one,p.two,p.three]
    change f 0 * _ + f 1 * _ + f 2 * _ = _
    rw [a1, a2]
    unfold V firstForm
    ring
  have hS : second W = V^2 * (t*nextForm a b c t r) := by
    simp only [W,twist_second,mul_pow,p.first,p.next,p.outer]
    change f 0*f 1*_ + f 1*f 2*_ + f 2*f 0*_ = _
    rw [a1,a2]
    unfold V nextForm
    ring
  have hD : W.det = V^3 * (t^2*r*lastForm a b c) := by
    simp only [W,twist,det_mul,det_diagonal,Fin.prod_univ_three,p.total]
    change f 0*f 1*f 2*_ = _
    rw [a1,a2]
    unfold V
    ring
  have eq : (f i+f k)^2 = (f i)^2*(1+q)^2 := by
    rw [← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ (nz i)]
  have eq' : f i*f k = (f i)^2*q := by
    rw [pow_two,mul_assoc,mul_div_cancel₀ _ (nz i)]
  have he : discr ((f i+f k)^2) (f i*f k) W.trace (second W) W.det = 0 := e j
  rw [eq,eq',hT,hS,hD] at he
  have s := discr_scale ((1+q)^2) q (firstForm a b c t r) (t*nextForm a b c t r)
    (t^2*r*lastForm a b c) (f i) (V / f i)
  rw [mul_div_cancel₀ _ (nz i),he] at s
  simp only [Complex.ofReal_div,div_pow]
  exact (mul_eq_zero.mp s.symm).resolve_left
    (mul_ne_zero (pow_ne_zero _ (nz i)) (pow_ne_zero _ (mul_ne_zero (nz 0) p.nv)))

theorem sorted_three (p : Support A B X w) (h : ¬ Commute X (diagReal w))
    (l : w 1 < w 0) (r : w 2 < w 1) : SeparateThree X w := by
  by_cases s : Function.Injective (rootsAt p 0)
  · exact simple_test p s
  obtain ⟨u,i,g⟩ := one_exception _ s
  obtain ⟨x,y,f⟩ := split_rank p u g
  obtain ⟨a,b,c,v⟩ := positions_from_rank p h
    (show 0 < rootsAt p 0 i from (scaled_pos p 0).eigenvalues_pos i) x y f
  have ht := div_pos (p.positive 1) (p.positive 0)
  have hr := div_pos (p.positive 2) (p.positive 1)
  have lt := (div_lt_one (p.positive 0)).mpr l
  have lr := (div_lt_one (p.positive 1)).mpr r
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    exact no_adjacent v.p ht lt hr lr (gap_line v p.positive 0 1 e)
  · by_contra! e
    exact no_adjacent v.p.reverse hr lr ht lt ((gap_line v p.positive 1 2 e).reverse ht hr hr)
  · by_contra! e
    have t := gap_line v p.positive 0 2 (fun j => by rw [gap_flip,e])
    have z : w 2 / w 0 = w 1 / w 0 * (w 2 / w 1) := by
      field_simp [(p.positive 0).ne', (p.positive 1).ne']
    rw [z] at t
    exact no_outer ht lt hr lr v.p v.sign t

theorem all_three (p : Support A B X w) (h : ¬ Commute X (diagReal w)) :
    SeparateThree X w := by
  let σ := Tuple.sort (fun i => -w i)
  let U := X.submatrix σ σ
  let b := w ∘ σ
  have tr (Z : Mat 3) : (Z.submatrix σ σ).trace = Z.trace := Equiv.sum_comp σ (fun i => Z i i)
  have diag : diagReal b = (diagReal w).submatrix σ σ := by
    ext i j
    simp [diagReal, b, diagonal_apply]
  let q : Support U (diagReal b) U b := {
    incl := 1
    iso := by simp
    faithful := p.faithful.submatrix σ.injective
    positive := fun i => p.positive _
    normA := (tr X).trans p.normA
    normB := by rw [diag,tr,p.normB]
    first := by simp
    second := by simp }
  have nc : ¬ Commute U (diagReal b) := by
    intro a
    apply h
    unfold Commute SemiconjBy at *
    unfold U at a
    rw [diag,submatrix_mul_equiv,submatrix_mul_equiv] at a
    ext i j
    simpa using congrArg (fun Z : Mat 3 => Z (σ.symm i) (σ.symm j)) a
  have le (i j : Fin 3) (l : i ≤ j) : b j ≤ b i :=
    neg_le_neg_iff.mp ((Tuple.monotone_sort (fun i => -w i)) l)
  have t : SeparateThree U b := by
    rcases (le 0 1 (by decide)).eq_or_lt with a|a
    · exact repeated_reference q (Or.inl a.symm) nc
    rcases (le 1 2 (by decide)).eq_or_lt with g|g
    · exact repeated_reference q (Or.inr (Or.inl g.symm)) nc
    exact sorted_three q nc a g
  have f (i j : Fin 3) (ij : i ≠ j) : ∃ l, gap (normalized X w) w i j l ≠ 0 := by
    obtain ⟨l,g⟩ := separate_all t (σ.symm i) (σ.symm j) (σ.symm.injective.ne ij)
    unfold U b at g
    rw [reorder_gap, σ.apply_symm_apply, σ.apply_symm_apply] at g
    exact ⟨l,g⟩
  exact ⟨f _ _ (by decide),f _ _ (by decide),f _ _ (by decide)⟩

theorem noncommuting_three (p : Support A B X w) (q : Support C D Y c') (hk : k ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q)) (hne : ¬ Commute X (diagReal w))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    3 = k ∧ Both A B C D :=
  larger_three p q hk hp hq E (all_three p hne) hl hr h

theorem noncommuting_atoms {n : ℕ} {M : Mat n} {d' : Fin n → ℝ}
    (p : Support A B M d') (q : Support C D Y c') (hn : n ≤ 3) (hk : k ≤ n)
    (hne : ¬ Commute M (diagReal d'))
    (hm : ∀ᶠ j in atTop, mass d' (atoms p j) = mass c' (atoms q j)) :
    n = k ∧ Both A B C D := by
  apply larger_atoms p q hn hk hm
  apply Eventually.frequently
  interval_cases n
  · exact Eventually.of_forall fun _ _ _ _ => Subsingleton.elim _ _
  · exact Eventually.of_forall fun _ _ _ _ => Subsingleton.elim _ _
  · exact injective_two p (binary_nondiagonal p hne)
  · exact injective_three p (all_three p hne)

theorem noncommuting_interval {n : ℕ} {M : Mat n} {d' : Fin n → ℝ}
    (p : Support A B M d') (q : Support C D Y c') (hn : n ≤ 3) (hk : k ≤ n)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q)) (hne : ¬ Commute M (diagReal d'))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    n = k ∧ Both A B C D := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  exact noncommuting_atoms p q hn hk hne (recover_atoms p q hp hq E ha hz e)

end SpectralPairs

