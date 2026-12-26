import Pencil
noncomputable section
namespace SpectralPairs
open Matrix QuantumCommon
open scoped MatrixOrder ComplexOrder
variable {n N : ℕ} {X Y : Mat n} {b : Fin n → ℂ}

theorem eval_scale (X : Mat n) (a z : ℂ) :
    Polynomial.eval (a*z) (a • X).charpoly =
    a ^ Fintype.card (Fin n) * Polynomial.eval z X.charpoly := by
  rw [eval_charpoly, eval_charpoly, scalar_apply, scalar_apply, ← det_smul, smul_sub,
    ← diagonal_smul]
  rfl

theorem same_scalar (h : X.IsHermitian) (k : Y.IsHermitian) (e : Samples X Y b N)
    (a : ℂ) (ha : a ≠ 0) (f : ∀ i, b i = a) : Both X (diagonal b) Y (diagonal b) := by
  have eq := e N le_rfl (by omega)
  rw [show b = fun _ => a from funext f] at eq ⊢
  simp only [twist, ← smul_eq_diagonal_mul] at eq
  rw [← smul_one_eq_diagonal]
  apply scalar_anchor h k
  apply Polynomial.funext
  intro z
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Fin n)) (pow_ne_zero N ha))
  rw [← eval_scale, ← eval_scale, eq]

def permuteMap (σ : Equiv.Perm (Fin n)) : PositiveTP (Fin n) (Fin n) where
  act := (reindexLinearEquiv ℂ ℂ σ σ).toLinearMap
  positive _ h := h.submatrix σ.symm
  trace_eq X := σ.symm.sum_comp (fun i => X i i)

theorem both_permute (σ : Equiv.Perm (Fin n)) (X : Mat n) (b : Fin n → ℂ) :
    Both X (diagonal b) (reindex σ σ X) (diagonal (b ∘ σ.symm)) := by
  have diag : reindex σ σ (diagonal b) = diagonal (b ∘ σ.symm) := by
    ext i j
    simp [reindex_apply, diagonal_apply]
  rw [← diag]
  exact ⟨⟨permuteMap σ, rfl, rfl⟩, ⟨permuteMap σ.symm,
    (reindex σ σ).symm_apply_apply _, (reindex σ σ).symm_apply_apply _⟩⟩

theorem Samples.permute (e : Samples X Y b N) (σ : Equiv.Perm (Fin n)) :
    Samples (reindex σ σ X) (reindex σ σ Y) (b ∘ σ.symm) N := by
  intro j l r
  have p (Z : Mat n) : twist (reindex σ σ Z) (b ∘ σ.symm) j = reindex σ σ (twist Z b j) := by
    ext i k
    simp only [twist, diagonal_mul, reindex_apply, submatrix_apply, Function.comp_apply]
  rw [p, p, charpoly_reindex, charpoly_reindex, e j l r]

theorem left_double {X Y : Mat 3} {b : Fin 3 → ℂ} (h : X.IsHermitian) (k : Y.IsHermitian)
    (e : Samples X Y b N) (hb : ∀ i, b i ≠ 0) (ab : b 0 = b 1) :
    Both X (diagonal b) Y (diagonal b) := by
  by_cases ac : b 0 = b 2
  · apply same_scalar h k e (b 0) (hb 0)
    intro i
    fin_cases i
    · rfl
    · exact ab.symm
    · exact ac.symm
  have p (j : ℕ) (Z : Mat 3) :
      (twist Z b j).trace = b 0 ^ j * (pairBlock Z).trace + b 2 ^ j * Z 2 2 := by
    rw [trace_fin_three, trace_fin_two]
    simp only [twist, diagonal_mul, ← ab, mul_add]
    rfl
  have q (j : ℕ) (Z : Mat 3) : second (twist Z b j) =
      (b 0 * b 0)^j * (pairBlock Z).det + (b 0 * b 2)^j *
        ((pairBlock Z).trace * Z 2 2 - (linkBlock Z).trace) := by
    rw [twist_second, det_fin_two, trace_fin_two, link_trace, ← ab, mul_comm (b 2)]
    change _ = _ * (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) + _ *
      ((Z 0 0 + Z 1 1) * Z 2 2 - _)
    unfold corner
    ring
  have r := fun j l u => trace_match (e j l u)
  have s := fun j l u => second_match (e j l u)
  simp only [p] at r
  simp only [q] at s
  obtain ⟨f,g⟩ := split_two (hb 0) (hb 2) ac r
  obtain ⟨t,z⟩ := split_two (mul_ne_zero (hb 0) (hb 0)) (mul_ne_zero (hb 0) (hb 2))
    (fun m => ac (mul_left_cancel₀ (hb 0) m)) s
  rw [f,g] at z
  have w : b = ![b 0,b 0,b 2] := by
    funext i
    fin_cases i
    · rfl
    · exact ab.symm
    · rfl
  rw [w]
  exact repeated_anchor h k f t g (e.det hb) (sub_right_inj.mp z) _ _

theorem permuted_double {X Y : Mat 3} {b : Fin 3 → ℂ} (h : X.IsHermitian) (k : Y.IsHermitian)
    (e : Samples X Y b N) (hb : ∀ i, b i ≠ 0) (σ : Equiv.Perm (Fin 3))
    (ab : b (σ.symm 0) = b (σ.symm 1)) : Both X (diagonal b) Y (diagonal b) :=
  (both_permute σ X b).trans ((left_double (h.submatrix σ.symm) (k.submatrix σ.symm)
    (e.permute σ) (fun i => hb (σ.symm i)) ab).trans (both_permute σ Y b).symm)

theorem small_pencil (hn : n ≤ 3) (h : X.IsHermitian) (k : Y.IsHermitian)
    (hb : ∀ i, b i ≠ 0) (e : Samples X Y b N) : Both X (diagonal b) Y (diagonal b) := by
  interval_cases n
  · exact same_scalar h k e 1 one_ne_zero (fun i => Fin.elim0 i)
  · exact same_scalar h k e (b 0) (hb 0) (fun i => congrArg b (Subsingleton.elim _ _))
  · by_cases ab : b 0 = b 1
    · apply same_scalar h k e (b 0) (hb 0)
      intro i
      fin_cases i
      · rfl
      · exact ab.symm
    have t := fun j l r => trace_match (e j l r)
    simp only [trace_fin_two, twist, diagonal_mul] at t
    obtain ⟨f,g⟩ := split_two (hb 0) (hb 1) ab t
    refine of_two h k ?_ (e.det hb) _
    intro i
    fin_cases i
    · exact f
    · exact g
  · by_cases ab : b 0 = b 1
    · exact left_double h k e hb ab
    by_cases bc : b 1 = b 2
    · exact permuted_double h k e hb (Equiv.swap 0 2) (by simpa [Equiv.swap_apply_def] using bc.symm)
    by_cases ca : b 2 = b 0
    · exact permuted_double h k e hb (Equiv.swap 1 2) (by simpa [Equiv.swap_apply_def] using ca.symm)
    exact simple_three h k e hb ab bc ca

end SpectralPairs
