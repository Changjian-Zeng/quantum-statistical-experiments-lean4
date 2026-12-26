import QuantumCommon.OrbitPacking

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]

open Real
open scoped Classical

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

/-- The lower bound controls the mean dimension of the label spaces. -/
theorem orbit_finite {R : T → Matrix F F ℂ} {a : I → T → ℝ} {p : I → ℝ} {L : ℝ}
    {E : J → Matrix F F ℂ} {X : I → J → Matrix F F ℂ} {q : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ x, (R x).PosSemidef) (hs : ∑ x, R x = 1)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, a i x ≤ 1)
    (hl : ∀ x, ∑ i, p i * a i x ≤ L)
    (he : ∀ j, (E j).IsHermitian) (hi : ∀ j, E j * E j = E j)
    (hx : ∀ i j, (X i j).PosSemidef) (hq : ∀ j, 0 ≤ q j)
    (ht : ∀ i j, (X i j).trace.re = q j)
    (hw : 15/16 ≤ orbitScore p (fun i => successField R (a i)) X)
    (hd : orbitLeak p E X ≤ 1/16) :
    (Real.sqrt (15/16) - 1/4)^2 ≤ L * (∑ j, q j * (E j).rank) ∧
    1/2 < L * (∑ j, q j * (E j).rank) := by
  have hm := fun i => success_effect hr hs (ha i) (hb i)
  exact orbit_scalar hw hd (orbit_packing hp (fun i => (hm i).1) (fun i => (hm i).2)
    (success_average hr hs p hl) he hi hx hq ht)

omit [DecidableEq F] in
theorem orbit_label_bound {E : J → Matrix F F ℂ} {q : J → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hn : ∑ j, q j = 1) (hk : ∀ j, (E j).rank ≤ k) :
    ∑ j, q j * (E j).rank ≤ (k:ℝ) := by
  calc
    _ ≤ ∑ j, q j * (k:ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hk j) (hq j)
    _ = _ := by rw [← Finset.sum_mul,hn,one_mul]

end QuantumCommon
