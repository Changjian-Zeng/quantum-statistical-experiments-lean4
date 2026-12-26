import QuantumFlags.PhysicalReturn
import QuantumFlags.CommonChannel

/-! Existence of an independently returned pure-component register
is equivalent to existence of a strictly positive classical one. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder Kronecker

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]

def HasPureReturn (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∃ (J H : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype H) (_ : DecidableEq H)
      (a b : J → ℝ) (x y : J → H → ℂ), PureFlags a b x y ∧
    CommonChannel (X ⊗ₖ rayState a x) (Y ⊗ₖ rayState b y)
      (rayState a x ⊗ₖ U) (rayState b y ⊗ₖ V)

def HasClassicalReturn (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (a b : J → ℝ),
    (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧ ∑ j, a j = 1 ∧ ∑ j, b j = 1 ∧
    CommonChannel (X ⊗ₖ labelState a) (Y ⊗ₖ labelState b)
      (labelState a ⊗ₖ U) (labelState b ⊗ₖ V)

section Basis
variable {J : Type} [Fintype J] [DecidableEq J]

private def basisRay (j i : J) : ℂ := if i = j then 1 else 0

private theorem basis_inner (j k : J) :
    rayInner (basisRay j) (basisRay k) = if j = k then 1 else 0 := by
  simp [rayInner, basisRay, apply_ite star, eq_comm]

private theorem basis_state (a : J → ℝ) : rayState a basisRay = labelState a := by
  ext i j
  by_cases e : i = j <;>
    simp [rayState, basisRay, labelState, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Complex.real_smul, mul_ite, e]

private theorem basis_flags (a b : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (ma : ∑ j, a j = 1) (mb : ∑ j, b j = 1) : PureFlags a b basisRay basisRay := by
  refine ⟨fun j => (ha j).le, fun j => (hb j).le, ma, mb,
    fun j k _ _ => basis_inner j k, fun j k _ _ => basis_inner j k,
    fun j k _ _ e => by rw [basis_inner, ite_eq_right e], ?_⟩
  have ne : (Finset.univ : Finset J).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at ma
    exact zero_ne_one ma
  obtain ⟨j,_⟩ := ne
  exact ⟨j, ha j, hb j, by simp [basis_inner]⟩

end Basis

/-- The basis implementation needs no rank or trace hypotheses. -/
theorem classical_to_pure (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :
    HasClassicalReturn X Y U V → HasPureReturn X Y U V := by
  rintro ⟨J, fj, dj, a, b, ha, hb, ma, mb, h⟩
  refine ⟨J, J, fj, dj, fj, dj, a, b, basisRay, basisRay, basis_flags a b ha hb ma mb, ?_⟩
  simpa only [basis_state] using h

/-- Faithfulness is imposed only on the two input matrices. -/
theorem pure_iff_classical [DecidableEq O] (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (hx : X.PosDef) (hy : Y.PosDef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn X Y U V ↔ HasClassicalReturn X Y U V := by
  refine ⟨?_, classical_to_pure X Y U V⟩
  rintro ⟨J, H, fj, dj, fh, dh, a, b, x, y, hf, R, fr, K, tp, l, r⟩
  obtain ⟨S, p, q, A, hp, hq, mp, mq, ht, hl, hr⟩ :=
    physical_replacement a b x y hf X Y U V hx hy tx ty tu tv K tp l r
  exact ⟨S, inferInstance, inferInstance, p, q, hp, hq, mp, mq,
    S × S × R, inferInstance, A, ht, hl, hr⟩

end QuantumFlags
