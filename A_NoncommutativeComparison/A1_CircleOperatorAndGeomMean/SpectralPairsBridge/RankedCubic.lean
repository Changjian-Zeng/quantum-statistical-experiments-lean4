import CubicRoot
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

theorem upper_of_rank {a : ℝ} (ha : 0 < a) {t s d x y z : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 a)) (hs : Tendsto s atTop (𝓝 0))
    (htx : ∀ j, t j = x j + y j + z j)
    (hsx : ∀ j, s j = x j * y j + x j * z j + y j * z j)
    (hdx : ∀ j, d j = x j * y j * z j)
    (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j)
    (ly : ∀ j, y j ≤ x j) (lz : ∀ j, z j ≤ x j) :
    ∀ᶠ j in atTop, upperCubic (t j) (s j) (d j) = x j := by
  have hm : Tendsto (fun j => t j - x j) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun j => s j / (a/6)) ?_ ?_ ?_
    · exact Eventually.of_forall fun j => by rw [htx]; linarith [hy j,hz j]
    · filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self ha))] with j hj
      have xl : a/6 ≤ x j := by linarith [htx j,ly j,lz j]
      rw [le_div_iff₀ (by positivity : 0 < a/6), htx, hsx]
      nlinarith [mul_le_mul_of_nonneg_left xl (add_pos (hy j) (hz j)).le, mul_pos (hy j) (hz j)]
    · simpa using hs.div_const (a/6)
  have hx : Tendsto x atTop (𝓝 a) := by
    simpa only [sub_sub_cancel, sub_zero] using ht.sub hm
  apply upperCubic_exact ha ht hs hx
  intro j
  rw [htx,hsx,hdx]
  ring

variable {X : Mat 3} {b : Fin 3 → ℝ}

theorem ranked_second (p : Support A B X b) (σ : Equiv.Perm (Fin 3)) (j : ℕ) :
    let Z := normalized X b
    let v := fun i k => (b (σ i) * b (σ k))^j
    let S := fun i k => (corner Z (σ i) (σ k)).re
    let x := fun i => atoms p j (σ i)
    v 0 1 * S 0 1 + v 1 2 * S 1 2 + v 2 0 * S 2 0 =
      v 0 1 * (x 0*x 1) + v 1 2 * (x 1*x 2) + v 2 0 * (x 2*x 0) := by
  let Z := normalized X b
  have t : (twist (Z.submatrix σ σ) (fun i => (b (σ i) : ℂ)) j).charpoly =
      (diagonal (fun i => (b (σ i) : ℂ)^j * (atoms p j (σ i) : ℂ))).charpoly := by
    have eq : twist (Z.submatrix σ σ) (fun i => (b (σ i) : ℂ)) j =
        reindex σ.symm σ.symm (twist Z (fun i => (b i : ℂ)) j) := by
      ext i k
      simp [twist]
    have eq' : diagonal (fun i => (b (σ i) : ℂ)^j * (atoms p j (σ i) : ℂ)) =
        reindex σ.symm σ.symm (diagonal (fun i => (b i : ℂ)^j * (atoms p j i : ℂ))) := by
      ext i k
      simp [diagonal_apply]
    rw [eq,eq',charpoly_reindex,charpoly_reindex]
    exact spectral_diagonal p j
  have e := second_match t
  rw [← diagonal_mul_diagonal, ← twist, twist_second, twist_second] at e
  have s : ∀ i k, corner (Z.submatrix σ σ) i k = corner Z (σ i) (σ k) :=
    fun _ _ => rfl
  have r (i k : Fin 3) (h : i ≠ k) :
      corner (diagonal (fun i => (atoms p j (σ i) : ℂ))) i k =
        ↑(atoms p j (σ i)*atoms p j (σ k)) := by
    simp [corner,h]
  simp only [s, r 0 1 (by decide),r 1 2 (by decide),r 2 0 (by decide)] at e
  have f := congrArg Complex.re e
  simp only [Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.ofReal_re] at f
  exact f

end SpectralPairs
