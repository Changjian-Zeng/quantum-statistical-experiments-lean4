import NxReturnBlocks
import NxReturnReport
import DcCalibration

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
open scoped Matrix.Norms.L2Operator

theorem return_calibrated [Nonempty D] (hx : ∀ i, IsQuantumState (X i))
    (hi : Function.Injective X) (hy : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i j, LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin →
      LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (V : T → Sq D) (d : ℝ), 0 ≤ d → d ≤ ε →
      (∀ i, IsQuantumState (V i)) →
      (∀ i, LinearMap.range (V i).mulVecLin ≤ LinearMap.range (Y i).mulVecLin) →
      (∀ i, ‖Y i - V i‖ ≤ d) → ∀ m : ℕ, ∃ a : ℕ, (a:ℝ) ≤ C * (m*d+1) ∧
        ∀ N : ℕ, plainBlocks X V N m → plainBlocks X Y (N+a) m := by
  obtain ⟨C,ε,hC,hε,h⟩ := fixed_calibration hx hi hy hs
  refine ⟨C,ε,hC,hε,?_⟩
  intro V d hd hd' hv hr hn m
  obtain ⟨a,ha,hf⟩ := h V d hd hd' hv hr hn m
  refine ⟨a,ha,fun N he => ?_⟩
  rw [Nat.add_comm]
  exact exact_trans (CentralTargetRates.trim_parallel (exact_id _) he) hf

theorem return_table {Ω : T → Sq W}
    (hm : Exact (fun i => tensorPowerMat (X i) n) Ω)
    (hc : Exact (fun i => tensorPowerMat (X i) c) Y) (hy : ∀ i, IsQuantumState (Y i))
    (hr : Exact (fun i => tensorPowerMat (X i) r) (fun i => diagLaw (p i)))
    (F : CPTPMap (Space m D (Fin b → D)) W) (B : T → Super m D Unit Unit)
    (hb : ∀ (i : T) (A : Sq W), ActionMap (B i) (A ⊗ₖ U) =
      F.apply (A ⊗ₖ tensorPowerMat (Y i) b) ⊗ₖ U)
    (G : T → CPTPMap E E)
    (he : ∀ i, (∑ j, (Rep p i j : ℂ) • (G j).apply (Ω i ⊗ₖ U)) +
      (Fail p i : ℂ) • ActionMap (B i) (Ω i ⊗ₖ U) = tensorPowerMat (V i) m ⊗ₖ U) :
    plainBlocks X V (n + b*c + r) m := by
  refine return_plain hm hc hy hr F G (fun i => ?_)
  rw [← hb]
  exact he i

theorem return_count {β q d C : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hm : (m:ℝ) ≤ q*n) (hb : (b:ℝ)*c ≤ β*n) (ha : (a:ℝ) ≤ C * (m*d+1)) :
    ((n + b*c + ⌈β*n⌉₊ + a : ℕ):ℝ) ≤ (1+2*β+C*q*d)*n + (C+1) := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ β*n by positivity)
  push_cast
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hd) hC
  linarith

end NoncommutingTargetRates
