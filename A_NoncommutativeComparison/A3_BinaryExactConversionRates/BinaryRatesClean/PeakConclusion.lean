import PeakGrid
import MatrixAdd
import MatrixTensor
import MatrixScale
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

open RegularBridge WindowBridge

structure Compatible (M : ∀ X : Packet L, Sq X.D) : Prop where
  pos : ∀ X, (M X).PosDef
  add : ∀ X Y, M (X.sum Y) = fromBlocks (M X) 0 0 (M Y)
  unitary : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ*U = 1 → U*Uᴴ = 1 →
      (∀ i, U * X.val i = Y.val i * U) → U * M X = M Y * U
  scale : ∀ (X : Packet L) {t : ℝ} (ht : 0<t),
      M (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) = t • M X
  tensor : ∀ (X : Packet L) (n : ℕ), M (X.tensor n) = tensorPowerMat (M X) n

theorem trace_law {M : ∀ X : Packet L, Sq X.D} (hd : 0<D) (h : Compatible M) :
    EvalLaw D (traceValue M D) where
  pos := trace_pos hd h.pos
  empty := fun X _ => trace_empty M D X
  add := PeakForms.trace_add hd h.pos h.add
  unitary := trace_unitary hd h.pos h.unitary
  scale := fun X {_} ht => trace_scale hd h.pos h.scale X ht
  tensor := trace_tensor hd h.pos h.tensor

variable [Fintype L] {c : L → ℝ} {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}

theorem common_witness [Nonempty Y.D] (h : Ordinary c g)
    (laws : ∀ i, Compatible (M i)) (p : CommonPeak c g M) {t : ℝ} (ht : 0 ≤ t)
    (fail : t * g Y < g X) :
    ∃ i, t * traceValue (M i) (∑ j,c j) Y < traceValue (M i) (∑ j,c j) X := by
  by_contra! test
  exact fail.not_ge (common_trace h (fun i W => ((laws i).pos W).posSemidef)
    (fun i => trace_law h.degree (laws i)) p X Y ht test)

theorem matrix_tests_of_compatible [DecidableEq L] {w : L → ℝ} {a b : ℕ}
    (h : ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
      ∀ c g T, Admissible (selected w P) c g T →
        ∃ (J : Type) (F : J → ∀ W : Packet {i // P i}, Sq W.D),
          (∀ i, Compatible (F i)) ∧ CommonPeak c g F ∧
          ∀ i, traceValue (F i) (∑ j,c j) (T (trim P X)) ^ a ≤
            traceValue (F i) (∑ j,c j) (T (trim P Y)) ^ b) :
    MatrixTests w X Y a b := by
  intro P d hp v f T e
  obtain ⟨J,F,laws,p,test⟩ := h P hp v f T e
  exact ⟨J,F,fun i W => ((laws i).pos W).posSemidef,
    fun i => trace_law e.1.degree (laws i),p,test⟩

end PeakForms
#print axioms PeakForms.Compatible
#print axioms PeakForms.trace_law
#print axioms PeakForms.common_witness
#print axioms PeakForms.matrix_tests_of_compatible
