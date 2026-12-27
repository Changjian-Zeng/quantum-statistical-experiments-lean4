import NxReturnChannel
import CtTrimFinal

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration
open scoped Kronecker ComplexOrder MatrixOrder

variable {m n b c a r : ℕ} {I D K T : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {X : T → Sq I} {Y V : T → Sq D}
local notation "W" => Fin m → D
local notation "E" => Space m D Unit
local notation "U" => (1 : Sq Unit)
open CentralTargetRates

omit [Fintype T] [DecidableEq T] in
theorem return_copies (hc : Exact (fun i => tensorPowerMat (X i) c) Y) (b : ℕ) :
    plainBlocks X Y (b*c) b := by
  obtain ⟨Φ,hΦ⟩ := exact_power hc b
  refine ⟨relabel (flatWord I b c) (Equiv.refl _) Φ,fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_flatten,relabel_apply,hΦ]
  rfl

theorem return_registers {Ω : T → Sq W}
    (hm : Exact (fun i => tensorPowerMat (X i) n) Ω)
    (hc : Exact (fun i => tensorPowerMat (X i) c) Y) (b : ℕ)
    (hr : Exact (fun i => tensorPowerMat (X i) r) (fun i => diagLaw (p i))) :
    Exact (fun i => tensorPowerMat (X i) (n + b*c + r))
      (fun i => (Ω i ⊗ₖ tensorPowerMat (Y i) b) ⊗ₖ diagLaw (p i)) :=
  trim_parallel (trim_parallel hm (return_copies hc b)) hr

theorem return_plain {Ω : T → Sq W}
    (hm : Exact (fun i => tensorPowerMat (X i) n) Ω)
    (hc : Exact (fun i => tensorPowerMat (X i) c) Y) (hy : ∀ i, IsQuantumState (Y i))
    (hr : Exact (fun i => tensorPowerMat (X i) r) (fun i => diagLaw (p i)))
    (F : CPTPMap (Space m D (Fin b → D)) W) (G : T → CPTPMap E E)
    (he : ∀ i, (∑ j, (Rep p i j : ℂ) • (G j).apply (Ω i ⊗ₖ U)) +
      (Fail p i : ℂ) • (F.apply (Ω i ⊗ₖ tensorPowerMat (Y i) b) ⊗ₖ U) =
        tensorPowerMat (V i) m ⊗ₖ U) :
    plainBlocks X V (n + b*c + r) m :=
  exact_trans (return_registers hm hc b hr)
    (return_exact Ω _ (fun i => (tensorPowerMat_isQuantumState (hy i) b).2)
      F G (fun i => tensorPowerMat (V i) m) he)

theorem return_blocks {Ω : T → Sq W}
    (hm : Exact (fun i => tensorPowerMat (X i) n) Ω)
    (hc : Exact (fun i => tensorPowerMat (X i) c) Y) (hy : ∀ i, IsQuantumState (Y i))
    (hr : Exact (fun i => tensorPowerMat (X i) r) (fun i => diagLaw (p i)))
    (F : CPTPMap (Space m D (Fin b → D)) W) (G : T → Super m D Unit Unit)
    (hg : ∀ j, QCert.channel (ActionMap (G j)))
    (he : ∀ i, (∑ j, (Rep p i j : ℂ) • ActionMap (G j) (Ω i ⊗ₖ U)) +
      (Fail p i : ℂ) • (F.apply (Ω i ⊗ₖ tensorPowerMat (Y i) b) ⊗ₖ U) =
        tensorPowerMat (V i) m ⊗ₖ U) :
    plainBlocks X V (n + b*c + r) m :=
  exact_trans (return_registers hm hc b hr)
    (return_super Ω _ (fun i => (tensorPowerMat_isQuantumState (hy i) b).2)
      F G hg (fun i => tensorPowerMat (V i) m) he)

omit [Fintype T] [DecidableEq T] in
theorem return_finish (hm : plainBlocks X V (n + b*c + r) m)
    (ha : Exact (fun i => tensorPowerMat (X i) a ⊗ₖ tensorPowerMat (V i) m)
      (fun i => tensorPowerMat (Y i) m)) :
    plainBlocks X Y (n + b*c + r + a) m := by
  rw [Nat.add_comm _ a]
  exact exact_trans (trim_parallel (exact_id _) hm) ha

end NoncommutingTargetRates
