import NestEqualBlend
import WeakLocal

noncomputable section
namespace NestEqual
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

theorem tensor_continuous {D : Type} (m : ℕ) :
    Continuous (fun T : Sq D => tensorPowerMat T m) := by
  apply continuous_matrix
  intro i j
  simp only [tensorPowerMat_apply]
  exact continuous_finsetProd _ fun l _ => continuous_id.matrix_elem _ _

variable {D : Type} [Fintype D] [DecidableEq D]
    {B A H K : Sq D} {a δ : ℝ}

theorem correct (hb : IsQuantumState B) (ha : IsQuantumState A) (pa : A.PosDef)
    (hh : IsQuantumState H) (hk : IsQuantumState K)
    (_al : 0 < a) (au : a < 1/2) (dl : 0 < δ) (du : δ < 1)
    (b : (1-δ) • ((1-a) • H + a • K) + δ • A = B)
    (e : (1-δ) • (a • H + (1-a) • K) + δ • A = A)
    (m : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∃ Φ Ψ : CPTPMap (Fin m → D) (Fin m → D),
        (1-a) • Φ.apply (tensorPowerMat (firstMix B A d) m) +
          a • Ψ.apply (tensorPowerMat (firstMix B A d) m) = tensorPowerMat B m ∧
        a • Φ.apply (tensorPowerMat A m) +
          (1-a) • Ψ.apply (tensorPowerMat A m) = tensorPowerMat A m := by
  obtain ⟨Φ,Ψ,f,g⟩ := chain hb ha hh hk dl du b e m
  have k := adjust (tensorPowerMat_isQuantumState hb m) (tensorPowerMat_isQuantumState ha m)
    (near_definite (tensorPowerMat_posDef pa m)) au (pow_pos dl m) (pow_le_one₀ dl.le du.le)
    Φ Ψ f g
  have h := ((tensor_continuous m).tendsto B).comp (firstMix_limit B A)
  filter_upwards [h.eventually k,Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with d t hd
  exact t (tensorPowerMat_isQuantumState (firstMix_state hb ha hd) m)

end NestEqual
#print axioms NestEqual.tensor_continuous
#print axioms NestEqual.correct
