import ChoiSeparation
import ChoiFunctional
import ChoiMarginal
import ChoiPositive

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : ι → Sq I} {Y : ι → Sq J}

omit [DecidableEq I] [DecidableEq J] in
theorem choiLeft_trace (C : Sq (I × J)) : (choiLeft C).trace = C.trace := by
  simp only [choiLeft,trace,diag_apply,of_apply,Fintype.sum_prod_type]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem choiLeft_hermitian {C : Sq (I × J)} (hc : C.IsHermitian) :
    (choiLeft C).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (∑ a, C (j,a) (i,a)) = ∑ a, C (i,a) (j,a)
  rw [star_sum]
  exact Finset.sum_congr rfl fun a _ => hc.apply (i,a) (j,a)

variable [Fintype ι]

def ChoiObstruction (X : ι → Sq I) (Y : ι → Sq J) (D : Sq I) (H : ι → Sq J) : Prop :=
  D.IsHermitian ∧ (∀ i, (H i).IsHermitian) ∧
  (D ⊗ₖ (1 : Sq J) + ∑ i, (X i)ᵀ ⊗ₖ H i).PosSemidef ∧
  D.trace.re + ∑ i, (H i * Y i).trace.re < 0

theorem obstruction_excludes {D : Sq I} {H : ι → Sq J}
    (v : ChoiObstruction X Y D H) : ¬ Exact X Y := by
  intro e
  have g := (Complex.nonneg_iff.mp (exact_marginal_nonneg e D H v.2.2.1)).1
  rw [Complex.add_re,Complex.re_sum] at g
  exact v.2.2.2.not_ge g

/-- Separate the image at fixed trace. Subtract the scalar threshold from
the multiplier of the input marginal to test the entire positive cone. -/
theorem choi_obstruction [Nonempty I] (hx : ∀ i, (X i).IsHermitian)
    (hy : ∀ i, (Y i).IsHermitian) (e : ¬ Exact X Y) :
    ∃ D H, ChoiObstruction X Y D H := by
  obtain ⟨f,u,lo,hi⟩ := choi_separate X Y e
  obtain ⟨D,H,hd,hh,hf⟩ := choi_functional f
  let s := u / (Fintype.card I : ℝ)
  have se : s * Fintype.card I = u := div_mul_cancel₀ _ (by positivity)
  have hd' : (D - s • (1 : Sq I)).IsHermitian := hd.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine ⟨D - s • (1 : Sq I),H,hd',hh,?_,?_⟩
  · apply choi_unit_test (choi_test_hermitian hx hd' hh) (Fintype.card_pos (α := I))
    intro C hc ht
    have b := hi C hc ht
    rw [hf _ (choiLeft_hermitian hc.isHermitian) _
        (fun i => choi_image_hermitian hc.isHermitian (hx i))] at b
    rw [choi_marginal_pairing]
    change 0 ≤ (((D - s • (1 : Sq I)) * choiLeft C).trace +
      ∑ i, (H i * linearOfChoi C (X i)).trace).re
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,choiLeft_trace,ht,
      Complex.add_re,Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.natCast_re,se,Complex.re_sum]
    linarith
  · rw [hf _ isHermitian_one _ hy,Matrix.mul_one] at lo
    rw [trace_sub,trace_smul,trace_one,Complex.sub_re,Complex.smul_re,smul_eq_mul,
      Complex.natCast_re,se]
    linarith

theorem exact_iff_no_obstruction [Nonempty I] (hx : ∀ i, (X i).IsHermitian)
    (hy : ∀ i, (Y i).IsHermitian) :
    Exact X Y ↔ ¬ ∃ D H, ChoiObstruction X Y D H :=
  ⟨fun e ⟨_,_,h⟩ => obstruction_excludes h e,
    fun p => by_contra fun e => p (choi_obstruction hx hy e)⟩

end QuantumCommon
