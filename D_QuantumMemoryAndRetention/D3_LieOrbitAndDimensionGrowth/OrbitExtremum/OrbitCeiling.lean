import RealOrbit

noncomputable section
namespace LieMemory
open Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Edge (d : ℕ) := {x : Fin d × Fin d // x.1 < x.2}

def edge_split (d : ℕ) : (Fin d × Fin d) ≃ (Edge d ⊕ Edge d ⊕ Fin d) where
  toFun x := if h : x.1 < x.2 then .inl ⟨x,h⟩ else
    if k : x.2 < x.1 then .inr (.inl ⟨x.swap,k⟩) else .inr (.inr x.1)
  invFun y := match y with
    | .inl a => a.val
    | .inr (.inl a) => a.val.swap
    | .inr (.inr i) => (i,i)
  left_inv := by
    rintro ⟨i,j⟩
    by_cases h : i < j
    · simp [h]
    by_cases k : j < i
    · simp [h,k]
    have e : i = j := le_antisymm (le_of_not_gt k) (le_of_not_gt h)
    simp [e]
  right_inv := by
    rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩|i)
    · change i < j at h
      simp [h]
    · change i < j at h
      simp [h,not_lt.mpr h.le]
    simp

theorem edge_dim (d : ℕ) : finrank ℝ (Edge d → ℂ) = d*(d-1) := by
  have h := Fintype.card_congr (edge_split d)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin] at h
  rw [← finrank_mul_finrank ℝ ℂ (Edge d → ℂ),Complex.finrank_real_complex,
    finrank_pi,Nat.mul_sub,Nat.mul_one]
  omega

variable {d : ℕ}

def edge_read (V : Submodule ℝ (Space d)) : V →ₗ[ℝ] (Edge d → ℂ) where
  toFun X x := X.val x.val.1 x.val.2
  map_add' := by intro X Y; rfl
  map_smul' := by intro r X; rfl

theorem edge_read_apply (V : Submodule ℝ (Space d)) (X : V) (x : Edge d) :
    edge_read V X x = X.val x.val.1 x.val.2 := rfl

def rotated_edges (U : Space d) (V : Submodule ℝ (Space d)) : V →ₗ[ℝ] (Edge d → ℂ) where
  toFun X x := (Uᴴ * X.val * U) x.val.1 x.val.2
  map_add' := by
    intro X Y
    funext x
    rw [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul]
    rfl
  map_smul' := by
    intro r X
    funext x
    rw [Submodule.coe_smul_of_tower,Matrix.mul_smul,Matrix.smul_mul]
    rfl

theorem rotated_diagonal {U Z : Space d} (hu : Uᴴ * U = 1)
    {v : Fin d → ℂ} (he : Z = U * diagonal v * Uᴴ) (Y : Space d) (i : Fin d) :
    (Uᴴ * action Z Y * U) i i = 0 := by
  have left : Uᴴ * Z = diagonal v * Uᴴ := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have right : Z * U = U * diagonal v := by
    rw [he,Matrix.mul_assoc,hu,Matrix.mul_one]
  have eq : Uᴴ * action Z Y * U = action (diagonal v) (Uᴴ * Y * U) := by
    change Uᴴ * (Complex.I • (Z * Y - Y * Z)) * U =
      Complex.I • (diagonal v * (Uᴴ * Y * U) - (Uᴴ * Y * U) * diagonal v)
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
      ← Matrix.mul_assoc Uᴴ Z,left,Matrix.mul_assoc Uᴴ (Y * Z),
      Matrix.mul_assoc Y Z,right]
    simp only [Matrix.mul_assoc]
  rw [eq]
  change (Complex.I • (diagonal v * (Uᴴ * Y * U) - (Uᴴ * Y * U) * diagonal v)) i i = 0
  rw [Matrix.smul_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm,sub_self,smul_zero]

theorem edge_zero {X : Space d} (hx : X.IsHermitian)
    (hd : ∀ i, X i i = 0) (hu : ∀ i j, i < j → X i j = 0) : X = 0 := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact hu i j h
  · exact hd i
  rw [← hx.eq,conjTranspose_apply,hu j i h,star_zero,Matrix.zero_apply]

theorem degree_ceiling {V : Submodule ℝ (Space d)} {Z : Space d}
    (hv : V ≤ hermitianPart d) (hz : Z.IsHermitian) : degree V Z ≤ d*(d-1) := by
  let U : Space d := hz.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hz.eigenvectorUnitary.2
  have hl : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hz.eigenvectorUnitary.2
  have he : Z = U * diagonal (Complex.ofReal ∘ hz.eigenvalues) * Uᴴ := hz.spectral_theorem
  have inj : Function.Injective (rotated_edges U (orbit V Z)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hx
    have hy : X.val.IsHermitian := by
      obtain ⟨Y,hy,eq⟩ := X.property
      rw [← eq]
      exact action_hermitian hz (hv hy)
    have hd (i : Fin d) : (Uᴴ * X.val * U) i i = 0 := by
      obtain ⟨Y,_,eq⟩ := X.property
      rw [← eq]
      exact rotated_diagonal hl he Y i
    have hh : (Uᴴ * X.val * U).IsHermitian := by
      rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        hy.eq,Matrix.mul_assoc]
    have h := edge_zero hh hd (fun i j h => congrFun hx ⟨(i,j),h⟩)
    have k := congrArg (fun M : Space d => U * M * Uᴴ) h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr,Matrix.one_mul,
      Matrix.mul_assoc,hr,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at k
    exact Subtype.ext k
  rw [← edge_dim]
  exact (LinearMap.finrank_range_of_inj inj).symm.trans_le (Submodule.finrank_le _)

theorem exponent_ceiling {h : ℕ} (X : Fin h → Space d) (a : Fin h) :
    exponent X a ≤ d*(d-1)/2 := by
  obtain ⟨Z,hz,eq⟩ := attained (hull (generators X a))
  rw [exponent,← eq]
  exact Nat.div_le_div_right (degree_ceiling (generated_hermitian X a) (generated_hermitian X a hz))

end LieMemory
