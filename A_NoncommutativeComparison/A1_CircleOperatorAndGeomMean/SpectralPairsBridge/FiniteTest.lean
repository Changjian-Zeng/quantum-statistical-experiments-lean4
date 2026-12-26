import NoCollision
noncomputable section
namespace SpectralPairs
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {m d n k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
  {b : Fin n → ℝ} {c : Fin k → ℝ}

theorem unit_edge {x y : ℂ} (e : x ≠ y) : edge ((1+1)^2) (1*1) x y ≠ 0 := by
  rw [show edge ((1+1)^2) (1*1) x y = (x-y)^2 by unfold edge; ring]
  exact pow_ne_zero _ (sub_ne_zero.mpr e)

theorem simple_test {X : Mat 3} {b : Fin 3 → ℝ} (p : Support A B X b)
    (e : Function.Injective (rootsAt p 0)) : SeparateThree X b := by
  have i : Function.Injective (scaled p 0) := by simpa [scaled, atoms, Function.Injective] using e
  have h (a d : Fin 3) : gap (normalized X b) b a d 0 ≠ 0 := by
    rw [gap_eval p]
    simp only [pow_zero]
    exact mul_ne_zero (mul_ne_zero (unit_edge (i.ne (by decide)))
      (unit_edge (i.ne (by decide)))) (unit_edge (i.ne (by decide)))
  exact ⟨⟨0,h _ _⟩, ⟨0,h _ _⟩, ⟨0,h _ _⟩⟩

section Two
variable {X : Mat 2} {b : Fin 2 → ℝ}

def binaryGap (X : Mat 2) (b : Fin 2 → ℝ) (j : ℕ) :=
  let Z := twist (normalized X b) (fun l => (b l : ℂ)) j
  let a := (b 0 : ℂ)^j
  let c := (b 1 : ℂ)^j
  a*c*Z.trace^2 - (a+c)^2*Z.det

theorem binary_geometric (hb : ∀ i, 0 < b i) (X : Mat 2) :
    GeometricSum (binaryGap X b) := by
  let v (l) := (b l : ℂ)
  let Z := normalized X b
  have w (l) : GeometricSum (fun j => v l ^ j) := GeometricSum.power (hb l)
  have t : GeometricSum (fun j => (twist Z v j).trace) := by
    simp only [trace_fin_two, twist, diagonal_mul]
    exact ((w 0).mul (.const _)).add ((w 1).mul (.const _))
  have d : GeometricSum (fun j => (twist Z v j).det) := by
    simp only [twist, det_mul, det_diagonal, Fin.prod_univ_two]
    exact ((w 0).mul (w 1)).mul (.const _)
  exact (((w 0).mul (w 1)).mul (t.pow 2)).sub ((((w 0).add (w 1)).pow 2).mul d)

theorem binary_eval (p : Support A B X b) (j : ℕ) :
    binaryGap X b j =
      edge (((b 0 : ℂ)^j+(b 1 : ℂ)^j)^2) ((b 0 : ℂ)^j*(b 1 : ℂ)^j)
        ((b 0 : ℂ)^j*(atoms p j 0 : ℂ)) ((b 1 : ℂ)^j*(atoms p j 1 : ℂ)) := by
  have h := spectral_diagonal p j
  unfold binaryGap
  simp only [trace_match h, det_match h, trace_fin_two, det_diagonal, diagonal_apply_eq,
    Fin.prod_univ_two, edge]
  ring

theorem injective_two (p : Support A B X b) (e : Function.Injective (rootsAt p 0)) :
    ∀ᶠ j in atTop, Function.Injective (atoms p j) := by
  have nz : binaryGap X b 0 ≠ 0 := by
    rw [binary_eval p]
    simp only [atoms, Nat.cast_zero, pow_zero, div_one, one_mul]
    simpa only [one_mul] using unit_edge
      (show (rootsAt p 0 0 : ℂ) ≠ (rootsAt p 0 1 : ℂ) from
      fun h => e.ne (by decide) (Complex.ofReal_injective h))
  filter_upwards [(binary_geometric p.positive X).eventual nz] with j hj
  have ne : atoms p j 0 ≠ atoms p j 1 := by
    intro a
    apply hj
    rw [binary_eval p, a, edge_zero]
  intro i k h
  fin_cases i <;> fin_cases k <;> try rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim

theorem binary_nondiagonal (p : Support A B X b) (hne : ¬ Commute X (diagReal b)) :
    Function.Injective (rootsAt p 0) := by
  have a : rootsAt p 0 0 ≠ rootsAt p 0 1 := by
    intro eq
    let M := turn (halfPower b 0) X
    have h : M.IsHermitian := (scaled_pos p 0).isHermitian
    have e : diagonal (RCLike.ofReal ∘ h.eigenvalues) = (rootsAt p 0 0 : ℂ) • (1 : Mat 2) := by
      rw [smul_one_eq_diagonal]
      apply diagonal_eq_diagonal_iff.mpr
      intro i
      fin_cases i
      · rfl
      · exact congrArg Complex.ofReal eq.symm
    have t := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, e] at t
    have u := turn_scalar (U := h.eigenvectorUnitary.val) h.eigenvectorUnitary.property.1
      (rootsAt p 0 0 : ℂ)
    have f : M = (rootsAt p 0 0 : ℂ) • (1 : Mat 2) := t.trans u
    have off (i j : Fin 2) (hij : i ≠ j) : X i j = 0 := by
      have z : M i j = 0 := by rw [f, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij, smul_zero]
      have nz (l : Fin 2) : ((b l ^ (((0 : ℝ)-1)/2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (p.positive _) _).ne'
      simp only [M, turn, halfPower, diagReal, diagonal_conjTranspose, mul_diagonal,
        diagonal_mul, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal] at z
      exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (nz j))).resolve_left (nz i)
    apply hne
    unfold Commute SemiconjBy
    ext i j
    rw [diagReal, mul_diagonal, diagonal_mul]
    by_cases ij : i = j
    · subst j
      exact mul_comm _ _
    · simp [off i j ij]
  intro i j t
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (a t).elim
  · exact (a t.symm).elim

end Two

theorem simple_separation (p : Support A B X b) (hn : n ≤ 3)
    (h : Function.Injective (rootsAt p 0)) : ∀ᶠ j in atTop, Function.Injective (atoms p j) := by
  interval_cases n
  · exact Eventually.of_forall fun _ _ _ _ => Subsingleton.elim _ _
  · exact Eventually.of_forall fun _ _ _ _ => Subsingleton.elim _ _
  · exact injective_two p h
  · exact injective_three p (simple_test p h)

theorem simple_interval (p : Support A B X b) (q : Support C D Y c) (hn : n ≤ 3) (hk : k ≤ 3)
    (hp : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0)) (hq : AnalyticOnNhd ℝ (curve q) (Set.Ioi 0))
    (E : Expansion (difference p q))
    (ix : Function.Injective (rootsAt p 0)) (iy : Function.Injective (rootsAt q 0))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    n = k ∧ Both A B C D :=
  separated_pair p q hn hp hq E (simple_separation p hn ix) (simple_separation q hk iy) hl hr h

end SpectralPairs
