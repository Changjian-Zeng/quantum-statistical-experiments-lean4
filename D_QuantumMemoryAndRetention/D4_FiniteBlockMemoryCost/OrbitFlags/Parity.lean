import RealOrbit
noncomputable section
namespace LieMemory
open Matrix Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem even_of_skew {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sk : ∀ x y, B x y = -B y x)
    (nd : ∀ y, (∀ x, B x y = 0) → y = 0) : Even (finrank ℝ V) := by
  let n := finrank ℝ V
  let b := finBasis ℝ V
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B (b i) (b j)
  have st : Mᵀ = -M := by
    ext i j
    exact sk (b j) (b i)
  have inv : M.det ≠ 0 := by
    intro he
    obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have row (i : Fin n) : B (b i) (b.equivFun.symm v) = 0 := by
      rw [Basis.equivFun_symm_apply, map_sum]
      have p := congrFun e i
      simpa only [mulVec, dotProduct, M, of_apply, map_smul, smul_eq_mul, mul_comm, Pi.zero_apply] using p
    apply hv
    apply b.equivFun.symm.injective
    rw [map_zero]
    apply nd
    intro x
    rw [← b.sum_repr x, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, row, smul_zero, Finset.sum_const_zero]
  by_contra h
  have odd : Odd n := Nat.not_even_iff_odd.mp h
  have eq := det_transpose M
  rw [st,det_neg,Fintype.card_fin,odd.neg_one_pow] at eq
  apply inv
  linarith

variable {d : ℕ}

theorem skew_trace (X Y Z : Space d) :
    (X * action Z Y).trace = -(Y * action Z X).trace := by
  change (X * (Complex.I • (Z*Y - Y*Z))).trace = -(Y * (Complex.I • (Z*X - X*Z))).trace
  simp only [Matrix.mul_smul, Matrix.mul_sub, trace_smul, trace_sub]
  rw [trace_mul_cycle' X Z Y, trace_mul_cycle' Y Z X]
  rw [← smul_neg, neg_sub]

theorem self_pair_zero {X : Space d} (h : X.IsHermitian) (e : (X * X).trace.re = 0) :
    X = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have k := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg
  exact Complex.ext (by rw [h.eq]; exact e) k.2.symm

def pairing (R : Submodule ℝ (Space d)) (Z : Space d) : R →ₗ[ℝ] R →ₗ[ℝ] ℝ where
  toFun X := {
    toFun Y := ((X : Space d) * action Z Y).trace.re
    map_add' := by intros; simp [Matrix.mul_add]
    map_smul' := by intros; simp }
  map_add' := by intros; ext; simp [Matrix.add_mul]
  map_smul' := by intros; ext; simp

theorem even_degree {V : Submodule ℝ (Space d)} (hc : ClosedUnderAction V)
    (hh : V ≤ hermitianPart d) {Z : Space d} (hz : Z ∈ V) : Even (degree V Z) := by
  let R := orbit V Z
  have sub : R ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hc Z hz x hx
  apply even_of_skew (pairing R Z)
  · intro x y
    change ((x : Space d) * action Z y).trace.re = -((y : Space d) * action Z x).trace.re
    rw [skew_trace, Complex.neg_re]
  · intro y hy
    have mem : action Z y ∈ R := ⟨y,sub y.property,rfl⟩
    have z : action Z y = 0 := self_pair_zero (hh (sub mem)) (hy ⟨_,mem⟩)
    apply Subtype.ext
    change (y : Space d) = 0
    apply self_pair_zero (hh (sub y.property))
    obtain ⟨x,_,e⟩ := y.property
    rw [← e, skew_trace, e, z, Matrix.mul_zero, trace_zero, neg_zero]
    rfl

theorem exact_exponent {h : ℕ} (X : Fin h → Space d) (a : Fin h) :
    peak (hull (generators X a)) = 2 * exponent X a := by
  obtain ⟨Z,hz,e⟩ := attained (hull (generators X a))
  obtain ⟨r,hr⟩ := even_degree (hull_closed _) (generated_hermitian X a) hz
  unfold exponent
  omega

end LieMemory
