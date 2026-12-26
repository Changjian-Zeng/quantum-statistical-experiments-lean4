import QuantumCommon.FcSigned
import QuantumCommon.FcFace

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

open ConsumerAlt

theorem fcShift (hx : (X 0).PosSemidef) (u : WinFace X) (v : WinFace Y)
    (hs : 0 ≤ s) (t : ℝ) (T : Finset ℚ) (C : Sq (u.W × v.W)) :
    WinSDP (fcFace u (exp_pos (-s)) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))) v
        (exp t) T C ↔ ShiftTest u v s t T C := by
  have hp := exp_pos (-s)
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [ShiftTest,altDomain_iff u v C 1]
  have he (q : ℚ) : (exp (-s)) ^ (-(q:ℝ)) = exp (s * (q:ℝ)) := by
    rw [← exp_mul,neg_mul_neg]
  have he' (q : ℚ) : (exp t) ^ (-(q:ℝ)) = exp (-t * (q:ℝ)) := by
    rw [← exp_mul,neg_mul,mul_neg]
  have hc := fcFace_core u hp ht
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨⟨h₁,h₂,?_,by simp⟩,fun q hq => ?_⟩
    · exact (congrArg (linearOfChoi C) hc.symm).trans h₃
    · have hh := h₄ q hq
      dsimp only at hh ⊢
      erw [fcFace_read u hp ht hx,he,he'] at hh
      exact hh
  · rintro ⟨⟨h₁,h₂,h₃,_⟩,h₄⟩
    refine ⟨h₁,h₂,?_,fun q hq => ?_⟩
    · exact (congrArg (linearOfChoi C) hc).trans h₃
    · dsimp only
      erw [fcFace_read u hp ht hx,he,he']
      exact h₄ q hq

theorem fcShift_exact (hx : (X 0).PosSemidef) (u : WinFace X) (v : WinFace Y)
    (hs : 0 ≤ s) (t : ℝ) (T : Finset ℚ) (C : Sq (u.W × v.W)) :
    WinSDP (fcFace u (exp_pos (-s)) (exp_le_one_iff.mpr (neg_nonpos.mpr hs))) v
        (exp t) T C ↔ WinSDP u v (exp (s+t)) T C :=
  (fcShift hx u v hs t T C).trans (shift u v s t T C)

end QuantumCommon
