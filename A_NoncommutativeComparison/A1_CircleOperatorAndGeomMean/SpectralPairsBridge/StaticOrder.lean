import BasisOrder
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

theorem single_atoms (p : Support A B X b) (hn : n ≤ 1) (j : ℕ) :
    atoms p j = atoms p 0 := by
  interval_cases n
  · exact funext (fun i => Fin.elim0 i)
  · have h := (normalized_det p j).symm.trans (normalized_det p 0)
    funext i
    fin_cases i
    simpa using h

theorem rank_cases (i : Fin 2) : i = hi ∨ i = lo := by
  obtain ⟨j,rfl⟩ := (rankIndex 2).surjective i
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {X : Mat 2} {b : Fin 2 → ℝ}

theorem constant_atoms (p : Support A B X b) (e : b lo = b hi) (j : ℕ) :
    atoms p j = atoms p 0 := by
  have r : (b lo / b hi)^j = (b lo / b hi)^0 := by
    rw [e, div_self (p.positive hi).ne', one_pow, pow_zero]
  funext i
  rcases rank_cases i with rfl|rfl
  · rw [(binary_atoms p j).1, (binary_atoms p 0).1, r]
  · rw [(binary_atoms p j).2, (binary_atoms p 0).2, r]

theorem normalized_value_pos (p : Support A B X b) (i : Fin 2) :
    0 < normalized X b i i := by
  rw [normalized,diagonal_mul,← Complex.ofReal_inv]
  exact mul_pos (Complex.pos_iff.mpr ⟨inv_pos.mpr (p.positive i),rfl⟩) p.faithful.diag_pos

theorem commute_factor (p : Support A B X b) (e : b lo < b hi) (h : Commute X (diagReal b)) :
    (normalized X b).det.re = (normalized X b hi hi).re * (normalized X b lo lo).re := by
  have m := congrArg (fun Z : Mat 2 => Z hi lo) h.eq
  simp only [diagReal,mul_diagonal,diagonal_mul] at m
  have v : X hi lo = 0 := by
    apply (mul_eq_zero.mp (show X hi lo * ((b lo : ℂ) - (b hi : ℂ)) = 0 by
      rw [mul_sub, m, mul_comm, sub_self])).resolve_right
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne e.ne)
  have f : ((normalized X b).submatrix (rankIndex 2) (rankIndex 2)).det =
      (normalized X b).det := det_match
    (charpoly_reindex (rankIndex 2).symm (normalized X b))
  have z : normalized X b hi lo = 0 := by rw [normalized, diagonal_mul, v, mul_zero]
  rw [← f, det_fin_two]
  change (normalized X b hi hi * normalized X b lo lo -
    normalized X b hi lo * normalized X b lo hi).re = _
  rw [z, zero_mul, sub_zero, Complex.mul_re, ← (Complex.pos_iff.mp (normalized_value_pos p hi)).2,
    zero_mul, sub_zero]

theorem eventually_constant (p : Support A B X b) (e : b lo < b hi)
    (h : Commute X (diagReal b)) :
    ∀ᶠ j in atTop, atoms p j = fun i => (normalized X b i i).re := by
  let Z := normalized X b
  have d : Z.det.re = (Z hi hi).re * (Z lo lo).re := commute_factor p e h
  have f := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos (p.positive lo) (p.positive hi)).le ((div_lt_one (p.positive hi)).mpr e)
  have g : Tendsto (fun j : ℕ => (b lo / b hi)^j * (Z lo lo).re) atTop (𝓝 0) := by
    simpa using f.mul_const (Z lo lo).re
  have a : 0 < (Z hi hi).re := normalized_pos p hi
  filter_upwards [g.eventually (gt_mem_nhds a)] with j hj
  have t := largeRoot_eq (a := (Z hi hi).re) (c := (Z lo lo).re) (z := (b lo / b hi)^j)
    rfl d hj.le
  funext i
  rcases rank_cases i with rfl|rfl
  · rw [(binary_atoms p j).1, t]
  · rw [(binary_atoms p j).2, t, d, mul_div_cancel_left₀ _ a.ne']

end SpectralPairs
