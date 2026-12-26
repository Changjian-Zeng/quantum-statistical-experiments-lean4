import QuantumCommon.AltHellyUnit

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

variable {I E Z : Type} [Fintype I]

def altValue (M : Z → E → Sq I) (j : Z × AltSphere I) (C : E) : ℝ :=
  (star j.2.val ⬝ᵥ (M j.1 C *ᵥ j.2.val)).re

theorem altValue_continuous [TopologicalSpace E] (M : Z → E → Sq I) (hf : ∀ z, Continuous (M z))
    (j : Z × AltSphere I) : Continuous (altValue M j) :=
  Complex.continuous_re.comp ((continuous_const (y := star j.2.val)).dotProduct
    ((hf j.1).matrix_mulVec (continuous_const (y := j.2.val))))

theorem altValue_continuous_param [TopologicalSpace Z] (M : Z → E → Sq I)
    (hj : ∀ C, Continuous fun z => M z C) (C : E) :
    Continuous fun j => altValue M j C := by
  have hx : Continuous fun j : Z × AltSphere I => j.2.val :=
    continuous_subtype_val.comp continuous_snd
  exact Complex.continuous_re.comp (hx.star.dotProduct (((hj C).comp continuous_fst).matrix_mulVec hx))

theorem altValue_affine [AddCommGroup E] [Module ℝ E] (M : Z → E → Sq I)
    (ha : ∀ z C D (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      M z (a • C + b • D) = a • M z C + b • M z D)
    (j : Z × AltSphere I) (C D : E) (a b : ℝ) (ha' : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    altValue M j (a • C + b • D) = a * altValue M j C + b * altValue M j D := by
  unfold altValue
  rw [ha j.1 C D a b ha' hb hab, add_mulVec, smul_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re, Complex.real_smul,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Simultaneous lower bounds for all unit directions have an optimal
    distribution of parameters and unit directions of bounded cardinality. -/
theorem altDomain_sphere_saddle {G : Type} [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (u : WinFace X) (v : WinFace Y)
    [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (M : Z → Sq (u.W × v.W) → Sq u.W) (hn : (altDomain u v).Nonempty)
    (hf : ∀ z, Continuous (M z)) (hj : ∀ C, Continuous fun z => M z C)
    (ha : ∀ z C D (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      M z (a • C + b • D) = a • M z C + b • M z D) :
    ∃ r : ℝ, ∃ x ∈ altDomain u v, (∀ j, r ≤ altValue M j x) ∧
      ∃ (q : Fin (altDim u.W v.W) → Z × AltSphere u.W) (w : Fin (altDim u.W v.W) → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ y ∈ altDomain u v, (∑ i, w i * altValue M (q i) y) ≤ r :=
  altDomain_saddle u v hn (altValue_continuous M hf) (altValue_continuous_param M hj)
    (altValue_affine M ha)

end QuantumCommon
