import QuantumDivergenceIdentification.Comparison
import QuantumDivergenceIdentification.Profiles
import NestStrictMonoid

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

theorem physicalOrder : Process R := ⟨NestTensor.refl,NestTensor.trans,NestTensor.join,NestTensor.drop⟩

structure Physical (f : Rows → ℝ≥0∞) : Prop where
  trivial : ∀ x, x.val 0 = x.val 1 → f x = 0
  tensor : ∀ x y, f (x.product y) = f x + f y
  channel : ∀ (x y : Rows) (Φ : CPTPMap x.D y.D), (∀ i, Φ.apply (x.val i) = y.val i) → f y ≤ f x

theorem descend {f : Rows → ℝ≥0∞} (d : Physical f) :
    ∃ g : M → ℝ≥0∞, Gauge R g ∧ ∀ x, g (place x) = f x := by
  have h (x y : Rows) (e : Exact x.val y.val) : f y ≤ f x := by
    obtain ⟨Φ,he⟩ := e
    exact d.channel x y Φ he
  let g : M → ℝ≥0∞ := Quotient.lift f (fun x y e => le_antisymm (h y x e.2) (h x y e.1))
  refine ⟨g,⟨d.trivial Rows.blank rfl,?_,?_⟩,fun _ => rfl⟩
  · intro a b
    obtain ⟨x,rfl⟩ := place_surj a
    obtain ⟨y,rfl⟩ := place_surj b
    exact d.tensor x y
  · intro a b
    obtain ⟨x,rfl⟩ := place_surj a
    obtain ⟨y,rfl⟩ := place_surj b
    exact h x y

theorem lift_physical {g : M → ℝ≥0∞} (d : Gauge R g) : Physical (fun x => g (place x)) := by
  refine ⟨?_,fun x y => d.sum (place x) (place y),fun x y Φ e => d.mono (place_exact.mpr ⟨Φ,e⟩)⟩
  intro x hx
  have h : R 0 (place x) := by
    obtain ⟨Φ,hΦ⟩ := constant_state_channel Rows.blank.D (x.val 0) (x.state 0)
    refine place_exact (x := Rows.blank) (y := x) |>.mpr ⟨Φ,fun i => ?_⟩
    rw [hΦ,(Rows.blank.state i).2,one_smul]
    fin_cases i
    · rfl
    · exact hx
  exact le_antisymm ((d.mono h).trans_eq d.empty) bot_le

structure LocalLaw (u : M) (f : physicalOrder.domain u → ℝ) : Prop where
  tensor : ∀ x y, f (x+y) = f x + f y
  channel : ∀ x y, R x.val y.val → f y ≤ f x

theorem local_divergence {u : M} {f : physicalOrder.domain u → ℝ} (h : LocalLaw u f) :
    Divergence (system physicalOrder u) f := by
  have z : f 0 = 0 := by
    have e := h.tensor 0 0
    rw [add_zero] at e
    linarith
  refine ⟨⟨z,h.tensor,?_⟩,h.channel⟩
  intro x n
  change f (n • x) = n * f x
  induction n with
  | zero => simp [z]
  | succ n ih => rw [succ_nsmul,h.tensor,ih]; push_cast; ring

theorem local_measure (u : M) {D : physicalOrder.domain u → ℝ} (d : LocalLaw u D) :
    D = 0 ∨ (0 < D (physicalOrder.unit u) ∧
      Represented (system physicalOrder u) (boundary physicalOrder u) D) :=
  extreme_representation physicalOrder u (local_divergence d)

theorem block_characterization (x y : Rows) :
    place y ∈ physicalOrder.domain (place x) ↔
      ∃ n : ℕ, ∃ Φ : CPTPMap (Fin n → x.D) y.D, ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (x.val i) n) = y.val i := by
  change (∃ n : ℕ, R (n • pack x.state) (pack y.state)) ↔ _
  exact exists_congr fun n => by rw [← power]; rfl

end QuantumDivergenceIdentification
