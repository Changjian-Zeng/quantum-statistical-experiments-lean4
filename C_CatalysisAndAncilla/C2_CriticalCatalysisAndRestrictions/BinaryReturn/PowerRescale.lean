import FlagPowers

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V S T G H : Matrix O O ℂ}
  {s P c : ℝ} {χ : ℝ → ℝ}

def Admissible (s : ℝ) (β : Option ℝ) : Prop :=
  match β with
  | some b => 2 * max s (1-s) ≤ b
  | none => True

def InteriorTest (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ)
    (β : Option ℝ) (s : ℝ) : Prop :=
  ∀ (d : ℝ), 0 < d → d < 1 → ∀ G H : Matrix O O ℂ, G.PosSemidef → H.PosSemidef →
    (G*blend d U V).trace.re + (H*V).trace.re = 1 →
    ¬ Limited X Y (U+V) V G H (character β) s 1

def BoundaryTest (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (β : Option ℝ) : Prop :=
  ∀ (d : ℝ), 0 < d → d < 1 → ∀ G : Matrix O O ℂ, G.PosSemidef →
    (G*blend d U V).trace.re = 1 → Limited X Y (U+V) V G 0 (character β) 0 1 →
    (U+V)*G*(U+V) = (U+V)*(U+V)

def AdmissibleTests (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  (∀ (s : ℝ) (β : Option ℝ), 0 < s → s < 1 → Admissible s β → InteriorTest X Y U V β s) ∧
  (∀ β, Admissible 0 β → BoundaryTest X Y U V β)

def AdmissibleComparison (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ (β : Option ℝ) (s P : ℝ) (G H : Matrix O O ℂ),
    G.PosSemidef → H.PosSemidef → 0 ≤ s → s < 1 → Admissible s β →
    Limited X Y (U+V) V G H (character β) s P →
    P ≤ (G*U).trace.re + (H*V).trace.re

omit [DecidableEq O] in
theorem scalar_trace (c : ℝ) (G U : Matrix O O ℂ) :
    (c • G * U).trace.re = c*(G*U).trace.re := by
  rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem scalar_value (c : ℝ) (G : Matrix O O ℂ) (x : Bool → ℂ)
    (B : Matrix (Bool × O) (Bool × O) ℂ) :
    value (c • G) x B = c * value G x B := scalar_trace c _ _

theorem rescale (hx : X.PosSemidef) (hy : Y.PosSemidef) (g : G.PosSemidef) (h : H.PosSemidef)
    (q : s < 1) (p : 0 ≤ c) (b : Limited X Y S T G H χ s P) :
    Limited X Y S T (c • G) (c • H) χ s (c*P) := by
  intro R f card x y u v K l m nz a t hu hv w z tp i j
  have d := mul_le_mul_of_nonneg_left (b R card x y u v K l m nz a t hu hv w z tp i j) p
  rw [mul_left_comm _ _ P] at d
  apply d.trans_eq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have f : 0 ≤ value G (u r) (branch X x (K r)) :=
    value_pos g ((hx.kronecker (posSemidef_vecMulVec_self_star x)).mul_mul_conjTranspose_same _)
  have k : 0 ≤ value H (v r) (branch Y y (K r)) :=
    value_pos h ((hy.kronecker (posSemidef_vecMulVec_self_star y)).mul_mul_conjTranspose_same _)
  rw [scalar_value,scalar_value,score_scale q f k p,mul_left_comm c]

theorem zero_right (b : Limited X Y S T G H χ 0 P) : Limited X Y S T G 0 χ 0 P := by
  simpa only [Limited,score,ite_true] using b

theorem upper_reset (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tv : V.trace = 1)
    (n : Normal χ) (g : G.PosSemidef) (h : H.PosSemidef) (l : 0 ≤ s) (r : s < 1)
    (b : Limited X Y (U+V) V G H χ s P) : P ≤ (G*V).trace.re + (H*V).trace.re := by
  obtain ⟨θ,E,d⟩ := detect_exists hx e
  have v : V ≤ U+V := le_add_of_nonneg_left hu.nonneg
  have a := exclusive d hx hy tx ty (hu.add hv) hv hv tv v le_rfl
    hv tv zero_le_one (by rw [one_smul]; exact v) n g h l r
    ((limited_iff hx hy (hu.add hv) hv g h r).mp b)
  have k := mul_nonneg d.pos.le (Complex.nonneg_iff.mp (trace_product g hv)).1
  split at a <;> linarith only [a,k]

theorem choose_mixture {x y z : ℝ} (a : 0 ≤ x) (b : 0 ≤ z)
    (p : x+z < P) (q : P ≤ y+z) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 0 < (1-d)*x+d*y+z ∧ (1-d)*x+d*y+z < P := by
  have h : 0 < y-x := by linarith
  let d := (P-(x+z))/(2*(y-x))
  have t : 0 < 2*(y-x) := by linarith
  have m : d*(2*(y-x)) = P-(x+z) := div_mul_cancel₀ _ t.ne'
  refine ⟨d,div_pos (sub_pos.mpr p) t,(div_lt_one t).mpr (by linarith),?_,?_⟩ <;>
    linarith only [a,b,p,m]

end FlagPowers
