import QuantumSynergy.LDLStep

/-! Exact elimination over the rational numbers. Materializing the reduced
matrix at each stage keeps later entry lookups independent of all earlier
elimination steps. The four-square routine is a parameter of this module. -/
namespace QuantumSynergy
open MultiHypCatalysis Matrix
namespace ExactFactors

variable {n k : ℕ}

/-- Store the entries in a rectangular array before recursing. -/
private def cache (A : Matrix (Fin k) (Fin n) ℚ) : Matrix (Fin k) (Fin n) ℚ :=
  let rows := Vector.ofFn fun i => Vector.ofFn (A i)
  Matrix.of fun i j => rows[i.val][j.val]

private theorem cache_eq (A : Matrix (Fin k) (Fin n) ℚ) : cache A = A := by
  ext i j
  simp [cache]

private def ratio (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (j : Fin (n+1)) : ℚ :=
  G 0 j / G 0 0

private def reduce (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => G i.succ j.succ - G i.succ 0 * ratio G j.succ

private def appendRows (B : Matrix (Fin k) (Fin n) ℚ) (v : Fin 4 → ℚ)
    (u : Fin (n+1) → ℚ) : Matrix (Fin (k+4)) (Fin (n+1)) ℚ :=
  let e : Fin k ⊕ Fin 4 ≃ Fin (k+4) := finSumFinEquiv
  let pad (i : Fin k) : Fin (n+1) → ℚ := Fin.cons 0 (B i)
  Matrix.of fun r j =>
    Sum.elim (fun i => pad i j) (fun l => v l * u j) (e.symm r)

/-- Compute one Schur complement and one four-square representation per pivot. -/
def compute (sq : ℚ → Fin 4 → ℚ) :
    {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin (4*n)) (Fin n) ℚ
  | 0, _ => Matrix.of fun _ j => Fin.elim0 j
  | _n+1, G =>
    let tail := compute sq (cache (reduce G))
    let v := Vector.ofFn (sq (G 0 0))
    cache (appendRows tail (fun i : Fin 4 => v[i.val]) (ratio G))

private theorem pivot_positive (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hp : IsPD (G.map (fun x => (x : ℂ)))) : 0 < G 0 0 := by
  simpa using Elimination.pivot_pos _ hp

private theorem symmetric (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hp : IsPD (G.map (fun x => (x : ℂ)))) (i : Fin (n+1)) : G 0 i = G i 0 := by
  have e := congrFun (congrFun hp.1.eq i) 0
  simpa [Matrix.conjTranspose_apply, RCLike.star_def] using e

private theorem reduce_positive (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hp : IsPD (G.map (fun x => (x : ℂ)))) : IsPD ((reduce G).map (fun x => (x : ℂ))) := by
  have eq : (reduce G).map (fun x => (x : ℂ)) =
      Elimination.remaining (G.map (fun x => (x : ℂ))) := by
    ext i j
    rw [Elimination.remaining, Matrix.of_apply, Elimination.col_entry _ hp]
    simp [reduce, ratio, Elimination.row]
  rw [eq]
  exact Elimination.remaining_pos _ hp

private theorem append_gram (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hp : IsPD (G.map (fun x => (x : ℂ))))
    (B : Matrix (Fin k) (Fin n) ℚ) (gram : Bᵀ * B = reduce G)
    (v : Fin 4 → ℚ) (norm : ∑ i, v i * v i = G 0 0) :
    (appendRows B v (ratio G))ᵀ * appendRows B v (ratio G) = G := by
  have ne := (pivot_positive G hp).ne'
  have one : ratio G 0 = 1 := div_self ne
  have col (i) : ratio G i * G 0 0 = G i 0 :=
    (div_mul_cancel₀ (G 0 i) ne).trans (symmetric G hp i)
  have first (j) : G 0 0 * ratio G j = G 0 j := mul_div_cancel₀ _ ne
  let e : Fin k ⊕ Fin 4 ≃ Fin (k+4) := finSumFinEquiv
  ext i j
  have pivot : (∑ l, (v l * ratio G i) * (v l * ratio G j)) =
      ratio G i * G 0 0 * ratio G j := by
    rw [← norm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, appendRows, Matrix.of_apply, e, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, pivot]
  cases i using Fin.cases with
  | zero => simp [one, first]
  | succ i =>
    rw [col]
    cases j using Fin.cases with
    | zero => simp [one]
    | succ j =>
      have aux := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A i j) gram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, reduce, Matrix.of_apply] at aux
      simp only [Fin.cons_succ, aux, sub_add_cancel]

theorem compute_correct (sq : ℚ → Fin 4 → ℚ)
    (hs : ∀ a : ℚ, 0 < a → (∑ i, sq a i * sq a i) = a)
    (G : Matrix (Fin n) (Fin n) ℚ) (hp : IsPD (G.map (fun x => (x : ℂ)))) :
    (compute sq G)ᵀ * compute sq G = G := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    have recGram := ih (reduce G) (reduce_positive G hp)
    rw [compute]
    simp only [cache_eq, Vector.getElem_ofFn]
    exact append_gram G hp _ recGram _ (hs _ (pivot_positive G hp))

end ExactFactors
end QuantumSynergy
