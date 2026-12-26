import PowerInterior
import PowerSize

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1700000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- Weak comparison on the original target, expressed for every lower bound. -/
def Comparison (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ (β : Option ℝ) (s P : ℝ) (G H : Matrix O O ℂ),
    G.PosSemidef → H.PosSemidef → 0 ≤ s → s < 1 →
    Limited X Y (U+V) V G H (character β) s P →
    P ≤ (G*U).trace.re + (H*V).trace.re

/-- At the zero endpoint the equation asserts scalar compression to the joint
support. Under the normalization that scalar must be one. -/
def NoWitness (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ (d : ℝ), 0 < d → d < 1 → ∀ β : Option ℝ,
    (∀ (s : ℝ) (G H : Matrix O O ℂ), 0 < s → s < 1 → G.PosSemidef → H.PosSemidef →
      (G*blend d U V).trace.re + (H*V).trace.re = 1 →
      ¬ Limited X Y (U+V) V G H (character β) s 1) ∧
    (∀ G : Matrix O O ℂ, G.PosSemidef → (G*blend d U V).trace.re = 1 →
      Limited X Y (U+V) V G 0 (character β) 0 1 → (U+V)*G*(U+V) = (U+V)*(U+V))

theorem comparison_of_return (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (f : Extended (Pure X Y) U V) : Comparison X Y U V := by
  intro β s P G H g h p q b
  exact original hx hy e tx ty hu hv tu tv f β g h p q
    ((limited_iff hx hy (hu.add hv) hv g h q).mp b)

theorem no_witness (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (f : Comparison X Y U V) : NoWitness X Y U V := by
  intro d hd hd' β
  constructor
  · intro s G H p q g h eq b
    exact interior hx hy e tx ty hu hv tv (character_normal β) g h p q hd hd'
      ((limited_iff hx hy (hu.add hv) hv g h q).mp b)
      (f β s 1 G H g h p.le q b) eq
  intro G g eq b
  have k := f β 0 1 G 0 g PosSemidef.zero le_rfl zero_lt_one b
  simp only [zero_mul,trace_zero,Complex.zero_re,add_zero] at k
  exact endpoint hx hy (cross_pair e).1 tx ty hu hv tu tv (character_normal β) g hd hd'
    ((limited_iff hx hy (hu.add hv) hv g PosSemidef.zero zero_lt_one).mp b) k eq

theorem necessary (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (f : Extended (Pure X Y) U V) :
    Comparison X Y U V ∧ NoWitness X Y U V := by
  have m := comparison_of_return hx hy e tx ty hu hv tu tv f
  exact ⟨m,no_witness hx hy e tx ty hu hv tu tv m⟩

end FlagPowers
