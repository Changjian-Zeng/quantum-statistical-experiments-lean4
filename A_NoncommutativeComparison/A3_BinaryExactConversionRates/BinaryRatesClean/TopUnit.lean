import TopPair

noncomputable section
namespace ExteriorPowers
open PeakForms TraceStates JointGrid SingleSign CongruentForms RegularBridge WindowBridge
open Matrix QCert BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem top_scale (m : Compatible M) (X : Packet L) [Nonempty X.D] (a : ℝ) (h : 0 < a) :
    topValue M 1 (stretchBy (fun _ => a) (fun _ => h) X) = a * topValue M 1 X := by
  let Y := stretchBy (fun _ => a) (fun _ => h) X
  have : Nonempty Y.D := inferInstanceAs (Nonempty X.D)
  let x := (m.pos X).1.eigenvalues
  obtain ⟨P, p, t, e⟩ := eigen_projection (m.pos X).1
  have z : binEval P (fun i => a * x i) = M Y := by
    have r : M Y = a • M X := m.scale X h
    rw [r, ← e]
    simp only [x, binEval, Finset.smul_sum, mul_smul]
  have s := topValue_eval (M := M) (X := Y) p t
    (fun i => (mul_pos h ((m.pos X).eigenvalues_pos i)).le) z 1
  change topValue M 1 Y = a * topValue M 1 X
  rw [s, top_eigen X (m.pos X), Real.rpow_one, Real.rpow_one]
  apply le_antisymm
  · exact peak_le fun i => mul_le_mul_of_nonneg_left (le_peak x i) h.le
  · obtain ⟨i, hi⟩ := peak_attained x
    change a * peak x ≤ peak (fun j => a * x j)
    rw [hi]
    exact le_peak (fun j => a * x j) i

theorem top_unit (m : Compatible M) : topValue M 1 (Packet.one L) = 1 := by
  let X := Packet.one L
  let e := Equiv.ofUnique (Fin 0 → Unit) Unit
  have r := trace_law (D := 1) one_pos m
  have eq : traceValue M 1 X = traceValue M 1 (X.tensor 0) := by
    refine r.unitary X (X.tensor 0) (permute e) (permute_iso e) (permute_coiso e) ?_
    intro i
    change permute e * (1 : Sq Unit) = tensorPowerMat (1 : Sq Unit) 0 * permute e
    rw [tensor_zero, Matrix.mul_one, Matrix.one_mul]
  rw [r.tensor, pow_zero] at eq
  have model := matrix_peak (D := 1) (M := M) one_pos r (fun Z => (m.pos Z).posSemidef)
  have u := model.upper X
  rw [show Fintype.card X.D = 1 from Fintype.card_unit, Nat.cast_one, one_mul] at u
  exact (le_antisymm (model.lower X) u).trans eq

end ExteriorPowers

#print axioms ExteriorPowers.top_scale
#print axioms ExteriorPowers.top_unit
