import BinaryGerm
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

theorem rebase_diag (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    diagReal (b ∘ σ) = (diagReal b).submatrix σ σ := by
  ext i j
  simp [diagReal, diagonal_apply]

def Support.rebase (p : Support A B X b) (σ : Equiv.Perm (Fin n)) :
    Support A B (X.submatrix σ σ) (b ∘ σ) where
  incl := p.incl.submatrix (Equiv.refl _) σ
  iso := by rw [conjTranspose_submatrix, submatrix_mul_equiv, p.iso]; simp
  faithful := p.faithful.submatrix σ.injective
  positive i := p.positive (σ i)
  normA := (Equiv.sum_comp σ (fun i => X i i)).trans p.normA
  normB := by
    rw [rebase_diag]
    exact (Equiv.sum_comp σ (fun i => diagReal b i i)).trans p.normB
  first := by rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, p.first]; rfl
  second := by
    rw [rebase_diag, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, p.second]
    rfl

theorem rebase_commute (X : Mat n) (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Commute (X.submatrix σ σ) (diagReal (b ∘ σ)) ↔ Commute X (diagReal b) := by
  unfold Commute SemiconjBy
  rw [rebase_diag, submatrix_mul_equiv, submatrix_mul_equiv]
  constructor
  · intro h
    ext i j
    simpa using congrArg (fun Z : Mat n => Z (σ.symm i) (σ.symm j)) h
  · intro h
    rw [h]

theorem rebase_curve (p : Support A B X b) (σ : Equiv.Perm (Fin n)) :
    curve (p.rebase σ) = curve p := by
  funext u
  have e : halfPower (b ∘ σ) u⁻¹ = (halfPower b u⁻¹).submatrix σ σ :=
    rebase_diag (fun i => b i ^ ((u⁻¹ - 1)/2)) σ
  have a : (turn (halfPower (b ∘ σ) u⁻¹) (X.submatrix σ σ)).charpoly =
      (turn (halfPower b u⁻¹) X).charpoly := by
    rw [turn, e, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    exact charpoly_reindex σ.symm (turn (halfPower b u⁻¹) X)
  have h := (scaled_pos (p.rebase σ) u⁻¹).isHermitian.roots_charpoly_eq_eigenvalues.symm.trans
    ((congrArg Polynomial.roots a).trans (scaled_pos p u⁻¹).isHermitian.roots_charpoly_eq_eigenvalues)
  have s := congrArg (fun v : Multiset ℂ => (v.map (fun z => z.re ^ u)).sum) h
  simp only [Multiset.map_map] at s
  unfold curve
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact s

theorem rebase_divergence (p : Support A B X b) (σ : Equiv.Perm (Fin n)) :
    divergence (p.rebase σ) = divergence p := by
  funext u
  rw [divergence, rebase_curve, divergence]

theorem rank_reorder (b : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone ((b ∘ σ) ∘ rankIndex n) := by
  let t := Tuple.sort (fun i => -b i)
  refine ⟨(rankIndex n).symm.trans t, ?_⟩
  intro i j l
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -b i) l)

end SpectralPairs
