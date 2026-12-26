import PeakTransfer
import MatrixPeak
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

variable [Fintype L] {c : L → ℝ} {I : Type*}
    {M : I → ∀ P : Packet L, Sq P.D}

def CommonPeak (c : L → ℝ) (g : Packet L → ℝ)
    (M : I → ∀ P : Packet L, Sq P.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ u : ℝ, 1 < u →
    ∃ i, symRadius c g X * topValue (M i) 1 Y ≤
      u * (symRadius c g Y * topValue (M i) 1 X)

theorem common_test (h : Ordinary c g) (hp : ∀ i P, (M i P).PosSemidef)
    (p : CommonPeak c g M) :
    PeakTest (spectralValue c g) (fun i => topValue (M i) (∑ j,c j)) := by
  intro X Y hx hy
  let d := ∑ j,c j
  have hd : 0 < d := h.degree
  have a : 1 < (2:ℝ)^d⁻¹ := Real.one_lt_rpow (by norm_num) (inv_pos.mpr hd)
  obtain ⟨i,hi⟩ := p X Y hx hy _ a
  have pos (Z : Packet L) : 0 ≤ topValue (M i) 1 Z := top_nonneg (hp i) one_pos Z
  have b := rpow_le_rpow (mul_nonneg (sym_nonneg h X) (pos Y)) hi hd.le
  rw [mul_rpow (sym_nonneg h X) (pos Y),mul_rpow (zero_le_one.trans a.le)
    (mul_nonneg (sym_nonneg h Y) (pos X)),← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    inv_mul_cancel₀ hd.ne',rpow_one,mul_rpow (sym_nonneg h Y) (pos X)] at b
  refine ⟨i,?_⟩
  dsimp only
  rw [top_power (hp i) h.degree Y,top_power (hp i) h.degree X]
  exact b

theorem common_trace (h : Ordinary c g) (hp : ∀ i P, (M i P).PosSemidef)
    (ev : ∀ i, EvalLaw (∑ j,c j) (traceValue (M i) (∑ j,c j)))
    (p : CommonPeak c g M) (X Y : Packet L) [Nonempty Y.D]
    {t : ℝ} (ht : 0 ≤ t)
    (test : ∀ i, traceValue (M i) (∑ j,c j) X ≤ t * traceValue (M i) (∑ j,c j) Y) :
    g X ≤ t * g Y :=
  peak_transfer h.degree (peak_model h) (fun i => matrix_peak h.degree (ev i) (hp i))
    (common_test h hp p) X Y ht test

theorem common_blocks (h : Ordinary c g) (hp : ∀ i P, (M i P).PosSemidef)
    (ev : ∀ i, EvalLaw (∑ j,c j) (traceValue (M i) (∑ j,c j)))
    (p : CommonPeak c g M) (X Y : Packet L) [Nonempty Y.D] (a b : ℕ)
    (test : ∀ i, traceValue (M i) (∑ j,c j) X ^ a ≤ traceValue (M i) (∑ j,c j) Y ^ b) :
    g X ^ a ≤ g Y ^ b := by
  let _ : Nonempty (Y.tensor b).D := inferInstanceAs (Nonempty (Fin b → Y.D))
  rw [← ordinary_power h,← ordinary_power h]
  have e := common_trace h hp ev p (X.tensor a) (Y.tensor b) (t:=1) zero_le_one (fun i => by
    rw [one_mul,(ev i).tensor,(ev i).tensor]
    exact test i)
  rwa [one_mul] at e

end PeakForms
#print axioms PeakForms.CommonPeak
#print axioms PeakForms.common_test
#print axioms PeakForms.common_trace
#print axioms PeakForms.common_blocks
