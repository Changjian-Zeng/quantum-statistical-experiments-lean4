import QuantumCommon.AtAngleWitness
import QuantumCommon.AtForwardTest
import QuantumCommon.AtReturnLimit
import QuantumCommon.AtReturnMonotone
import QuantumCommon.AtPacket
import QuantumCommon.AtValue
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}
def AtCofinal (Z : Fin 2 → Sq I) (R : Fin 2 → Sq (Fin 2)) (Y : Fin 2 → Sq O)
    (α β : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k m : ℕ, N ≤ k ∧ 0 < k ∧ 0 < m ∧
    Exact (fun i => fcBlock R m i ⊗ₖ fcBlock Z (k*m*α) i) (fcBlock Y (k*m*β))

theorem atRead_nec {α β : ℕ} {t : ℝ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : AtRead Z X) (hy : AtRead Y T) (ht : 0 < t) (hu : t ≤ 1)
    (ha : 0 < α) (hb : 0 < β)
    (he : AtCofinal Z (fun i => vecProj (jdGramRays t i)) Y α β)
    (u v : ℝ) (hu' : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    β*T u v ≤ α*X u v := by
  refine atReturn_limit α β (Fintype.card I) (Fintype.card O) _ _ (-2*log t) ?_
  intro N
  obtain ⟨k,m,hn,hk,hm,h⟩ := he N
  obtain ⟨D,fi,ne,s,P,E,a,c,h₁,hK,h₁'⟩ := hx (k*m*α) (by positivity)
  obtain ⟨J,fj,nj,w,Q,F,b,d,h₂,hB,h₂'⟩ := hy (k*m*β) (by positivity)
  refine ⟨k,m,_,_,hn,hk,hm,Fintype.card_pos,Fintype.card_pos,hK,hB,?_⟩
  obtain ⟨g,hg⟩ := (h₁' u v hu' hv).2
  obtain ⟨hz,ht',hr⟩ := atReturn_rays ht.le hu m
  rw [hr] at h
  obtain ⟨H,fh,U,htU,hU,hval⟩ := h₁.witness_ray hz ht' h g
  have hp := h₁.mass (fcBlock_state hZ (k*m*α))
  have hq := h₂.mass (fcBlock_state hY (k*m*β))
  have hi := atForward_test (htU 0) (htU 1) (hp 0 g).1 (hp 1 g).1 (hU 0) (hU 1) h₂
  have hc := mul_pos (pow_pos ht m) (h₁.ha g).pos
  rw [hval,Complex.norm_real,Real.norm_of_nonneg hc.le] at hi
  obtain ⟨j,hj⟩ := atReturn_mono_score (p := fun j => (F j).trace.re*b 0 j)
    (q := fun j => (F j).trace.re*b 1 j) (d := d)
    (hp 0 g).1 (hp 1 g).1 hc (fun j => (hq 0 j).1) (fun j => (hq 1 j).1)
    (fun j => (h₂.ha j).pos) hu' hv hi
  have hlo := (h₂' u v hu' hv).1 j
  unfold atScore at hj hg hlo
  rw [log_mul (pow_pos ht m).ne' (h₁.ha g).pos.ne',log_pow] at hj
  push_cast at hlo hg ⊢
  linarith only [hlo,hg,hj]

end QuantumCommon
