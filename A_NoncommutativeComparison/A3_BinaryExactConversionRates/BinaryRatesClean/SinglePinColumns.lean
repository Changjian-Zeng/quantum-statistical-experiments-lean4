import SinglePinAmplify

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

variable {n : ℕ} {s t : ℝ}

theorem pin_columns (hz : ∀ i, IsQuantumState (Z i)) (u : Charts Z)
    (w : Charts (WordFixed.compressed Z n)) (hu : s < 1) :
    let c := u.ready hz w
    let X := tensorPowerMat (CFC.sqrt (u.form 1 s)) n
    let A := CFC.sqrt (w.form 1 s)
    Full (kraus_channel (u.columns w) c.gram) A X s 0 ∧
    Full (columnShrink (u.columns w) c.hp) X A s 0 := by
  intro c X A
  obtain ⟨mx,_,q⟩ := u.root_data hz w 1 s
  rw [u.root_tensor hz] at mx q
  have px : X.PosSemidef :=
    tensorPowerMat_posSemidef (CFC.sqrt_nonneg (u.form 1 s)).posSemidef n
  have pa : A.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have e : A*A = w.form 1 s :=
    CFC.sqrt_mul_sqrt_self _ (w.form_pos ((word_exact Z n).2.2 hz) 1 s)
  exact (pin_action c px pa mx (s := s) (fun j => by rw [e]; exact q j)).full hu

theorem pin_restore (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y)
    (w : Charts (WordFixed.compressed Z n)) (y : Charts (WordFixed.compressed Y n))
    (hk : 2 ≤ k) (Ψ : CPTPMap w.F y.F)
    (e : Ψ.apply (baseState w) = baseState y)
    (g : ∀ i : Nodes k, Full Ψ (CFC.sqrt (w.form 1 i.val)) (CFC.sqrt (y.form 1 i.val))
      (weight k i) t) :
    ∃ Φ : CPTPMap (Fin n → u.F) (Fin n → v.F),
      Φ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
      ∀ i : Nodes k, Full Φ (tensorPowerMat (CFC.sqrt (u.form 1 i.val)) n)
        (tensorPowerMat (CFC.sqrt (v.form 1 i.val)) n) (weight k i) t := by
  refine ⟨(kraus_channel (v.columns y) (v.ready hy y).gram).comp
    (Ψ.comp (columnShrink (u.columns w) (u.ready hz w).hp)), ?_,fun i => ?_⟩
  · rw [CPTPMap.comp_apply,CPTPMap.comp_apply,(anchor_columns hz u w).2,e,(anchor_columns hy v y).1]
  · have hu : i.val < 1 := (nodes_open hk i).2.1
    have a := ((pin_columns hz u w hu).2.trans (g i)).trans (pin_columns hy v y hu).1
    rwa [zero_add,add_zero] at a


end PinnedRates
#print axioms PinnedRates.pin_columns
#print axioms PinnedRates.pin_restore