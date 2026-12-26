import JointDiagonal
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A B : Mat m} {X : Mat n} {b : Fin n → ℝ}

theorem paired_pos {U Z : Mat n} {a : Fin n → ℂ} (h : Z.PosDef)
    (e : Uᴴ * U = 1) (g : Z * U = U * diagonal a) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ Z * U = U * diagReal c := by
  have i : Function.Injective U.mulVec := by
    intro x y t
    have u := congrArg (Uᴴ).mulVec t
    simpa only [mulVec_mulVec, e, one_mulVec] using u
  have k := h.conjTranspose_mul_mul_same i
  rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,e,one_mul,posDef_diagonal_iff] at k
  have z (j) := Complex.pos_iff.mp (k j)
  refine ⟨fun j => (a j).re, fun j => (z j).1,?_⟩
  have f : a = fun j => ((a j).re : ℂ) := funext fun j => Complex.ext rfl (z j).2.symm
  exact g.trans (congrArg (fun l => U * diagonal l) f)

theorem paired_likelihood (p : Support A B X b) (h : Commute X (diagReal b)) :
    ∃ (U : Mat n) (c y : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i, 0 < c i) ∧ (∀ i, 0 < y i) ∧
      X * U = U * diagReal (c*y) ∧ diagReal b * U = U * diagReal c := by
  have d : (diagReal b).PosDef :=
    PosDef.diagonal (fun i => Complex.pos_iff.mpr ⟨p.positive i,rfl⟩)
  let W : Fin 2 → Mat n := ![X, diagReal b]
  have w : ∀ i, (W i).IsHermitian := by
    intro i
    fin_cases i
    · exact p.faithful.isHermitian
    · exact d.isHermitian
  have k : ∀ i j, Commute (W i) (W j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact h
    · exact h.symm
    · exact Commute.refl _
  obtain ⟨U,l,r,t⟩ := paired_unitary w k
  obtain ⟨_,f⟩ := t 0
  obtain ⟨_,g⟩ := t 1
  obtain ⟨a,ha,ea⟩ := paired_pos p.faithful l f
  obtain ⟨c,hc,ec⟩ := paired_pos d l g
  refine ⟨U,c,a / c,l,r,hc,fun i => div_pos (ha i) (hc i),?_,ec⟩
  have v : c * (a/c) = a := funext fun i => mul_div_cancel₀ _ (hc i).ne'
  rwa [v]

theorem paired_power {U : Mat n} {c : Fin n → ℝ} (g : diagReal b * U = U * diagReal c)
    (s : ℝ) : halfPower b s * U = U * halfPower c s := by
  ext i j
  simp only [halfPower,diagReal,diagonal_mul,mul_diagonal]
  by_cases e : U i j = 0
  · simp [e]
  have t := congrArg (fun Z : Mat n => Z i j) g
  simp only [diagReal,diagonal_mul,mul_diagonal] at t
  rw [mul_comm (U i j)] at t
  rw [Complex.ofReal_injective (mul_right_cancel₀ e t), mul_comm]

theorem paired_sum {U Z : Mat n} (l : Uᴴ * U = 1) (r : U * Uᴴ = 1)
    (h : Z.IsHermitian) (t : Fin n → ℝ) (e : Z * U = U * diagReal t) (u : ℝ) :
    ∑ i, h.eigenvalues i ^ u = ∑ i, t i ^ u := by
  have f : Z.charpoly = (diagReal t).charpoly := by
    calc
      Z.charpoly = (Z*U*Uᴴ).charpoly := by rw [Matrix.mul_assoc,r,mul_one]
      _ = (Uᴴ*(U * diagReal t)).charpoly := by rw [e,charpoly_mul_comm]
      _ = (diagReal t).charpoly := by rw [← Matrix.mul_assoc,l,one_mul]
  have a : Z.charpoly.roots = Multiset.map (fun i => (t i : ℂ)) Finset.univ.val := by
    rw [f,diagReal,charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have s := congrArg (fun v : Multiset ℂ => (v.map (fun z => z.re ^ u)).sum)
    (h.roots_charpoly_eq_eigenvalues.symm.trans a)
  simp only [Multiset.map_map] at s
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact s

theorem commuting_curve (p : Support A B X b) (h : Commute X (diagReal b)) :
    ∃ c y : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 < y i) ∧
      ∀ u > 0, curve p u = moment c y u := by
  obtain ⟨U,c,y,l,r,hc,hy,f,g⟩ := paired_likelihood p h
  refine ⟨c,y,hc,hy,fun u hu => ?_⟩
  have z (d : Fin n → ℝ) : (halfPower d u⁻¹)ᴴ = halfPower d u⁻¹ := by
    simp [halfPower,diagReal,diagonal_conjTranspose,Pi.star_def]
  have e : turn (halfPower c u⁻¹) (diagReal (c*y)) =
      diagReal (fun i => (c i ^ u⁻¹) * y i) := by
    rw [turn,z,halfPower,diagReal,diagReal,diagReal,diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply diagonal_eq_diagonal_iff.mpr
    intro i
    simp only [Pi.mul_apply,← Complex.ofReal_mul]
    congr 1
    have eq : c i ^ u⁻¹ = c i ^ ((u⁻¹-1)/2) * c i ^ ((u⁻¹-1)/2) * c i := by
      rw [← Real.rpow_add (hc i), show (u⁻¹-1)/2 + (u⁻¹-1)/2 = u⁻¹-1 by ring,
        Real.rpow_sub (hc i), Real.rpow_one, div_mul_cancel₀ _ (hc i).ne']
    rw [eq]
    ring
  have a : turn (halfPower b u⁻¹) X * U = U * diagReal (fun i => (c i ^ u⁻¹) * y i) := by
    rw [← e, turn, turn, z, z, Matrix.mul_assoc, paired_power g,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ X U, f, ← Matrix.mul_assoc,
      paired_power g, Matrix.mul_assoc U, Matrix.mul_assoc U]
  unfold curve rootsAt
  rw [paired_sum l r _ _ a]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.mul_rpow (Real.rpow_pos_of_pos (hc i) _).le (hy i).le,
    ← Real.rpow_mul (hc i).le, inv_mul_cancel₀ hu.ne', Real.rpow_one,
    Real.rpow_def_of_pos (hy i), mul_comm (Real.log _)]

end SpectralPairs

