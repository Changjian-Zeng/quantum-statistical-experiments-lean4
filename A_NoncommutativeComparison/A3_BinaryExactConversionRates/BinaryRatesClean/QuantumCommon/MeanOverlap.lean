import QuantumCommon.MeanDualLoss
import QuantumCommon.MeanBlockFid

/-! Swapping the columns of the second purification gives a
dimension-free obstruction to recovery of the two labels. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {u v : ℝ}

theorem mean_purification_pair (u v : ℝ) :
    ∃ P Q : Sq (Fin 2), P * Pᴴ = meanOutput u v (4/5) ∧
      Q * Qᴴ = meanOutput u v (1/5) ∧ (Pᴴ*Q).trace = ((2*u*v:ℝ):ℂ) := by
  let w := √(1/5:ℝ)
  let P : Sq (Fin 2) := !![2*(u:ℂ)*w,(v:ℂ)*w;2*(v:ℂ)*w,(u:ℂ)*w]
  let Q : Sq (Fin 2) := !![2*(v:ℂ)*w,(u:ℂ)*w;2*(u:ℂ)*w,(v:ℂ)*w]
  have e : (w:ℂ)^2 = 1/5 := by
    rw [← Complex.ofReal_pow,show w^2=1/5 by exact Real.sq_sqrt (by norm_num)]
    norm_num
  have hc : starRingEnd ℂ (2:ℂ) = 2 := by
    rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  refine ⟨P,Q,?_,?_,?_⟩
  · rw [mean_output_entries]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [P,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> rw [e,hc] <;> ring
  · rw [mean_output_entries]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Q,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> rw [e,hc] <;> ring
  · simp [P,Q,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
    ring_nf
    rw [e,hc]
    ring

theorem mean_overlap_lower (hv : 0 < v) (hu : v < u) (e : u^2+v^2=1) :
    2*u*v ≤ rootFidelity (meanOutput u v (4/5)) (meanOutput u v (1/5)) := by
  obtain ⟨_,_,ha,hb,_⟩ := mean_path_loss hv hu e
  obtain ⟨P,Q,hp,hq,he⟩ := mean_purification_pair u v
  have hh := uhlmann_purification_le ha.1.posSemidef hb.1.posSemidef P Q hp hq
  rwa [he,Complex.norm_real,Real.norm_of_nonneg
    (by have := hv.trans hu; positivity : 0 ≤ 2*u*v)] at hh
end QuantumCommon
