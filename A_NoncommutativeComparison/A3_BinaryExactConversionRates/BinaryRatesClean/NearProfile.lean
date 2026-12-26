import ProfileData
import ProfileBox
import ProfileRange
import PeakAssembly
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

theorem near_profile (h : Ordinary c g) {N b η C D : ℝ} (hn : 0 < N) (hb : 0 < b)
    (he : 0 < η) (hd : 0 < D) (gap : 1 + (C+η) < D * (b/4)^2)
    (p : Near c g N b η C) :
    ∃ ψ, PeakData ψ N b D η (C+η) ∧ Realized c g ψ := by
  obtain ⟨W,ne,T,m,M,hm,hM,lo,hi,q,tu,tv,small⟩ := p
  let B := exp (N*b) • ((1:Sq W.D)-T)
  let K := exp (η*N) / symRadius c g W
  have r := (radius_pos_iff h W).mpr ne
  have hk : 0 < K := div_pos (exp_pos _) r
  have e := profile_range T (one_le_exp_iff.mpr (mul_pos hn hb).le) tu tv
  have pd (z : ℝ) (hz : z ∈ Set.Ioo (-1:ℝ) 1) : (T+z • B).PosDef := (e z hz).1
  have inc : Set.Ioo (0:ℝ) 1 ⊆ Set.Ioo (-1:ℝ) 1 :=
    fun _ hz => ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  refine ⟨fun z => K * profile c g W T B z,
    ⟨hn,hb,hd,he,gap,?_,?_,?_,?_⟩,⟨W,ne,T,B,K,hk,pd,?_,fun _ => rfl⟩⟩
  · exact continuousOn_const.mul ((profile_continuous (X:=W) h
      (fun z hz => (pd z hz).posSemidef)).mono inc)
  · intro z hz
    exact mul_pos hk ((envelope_pos (X:=W) h (pd z (inc hz))).trans_le (le_max_left _ _))
  · have eq : T + exp (-N*b) • B = 1 := by
      rw [show B = exp (N*b) • ((1:Sq W.D)-T) from rfl,smul_smul,← exp_add,show -N*b+N*b=0 by ring,exp_zero,one_smul]
      abel
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hk.le)
    rw [eq,envelope_identity h]
    exact (div_mul_cancel₀ _ r.ne').symm.le
  · intro z hz
    have a (u : ℝ) (hu : u ∈ Set.Ioo (-1:ℝ) 1) :
        envelope c g W (T+u • B) ≤ exp (C*N) * symRadius c g W :=
      (envelope_box (X:=W) h (pd u hu) (e u hu).2 hm hM lo hi).trans
        (mul_le_mul_of_nonneg_right q r.le)
    refine le_trans (mul_le_mul_of_nonneg_left (max_le (a z (inc hz))
      (a (-z) ⟨neg_lt_neg hz.2,by linarith [hz.1]⟩)) hk.le) ?_
    rw [add_mul,exp_add,mul_left_comm K,show K * symRadius c g W = exp (η*N)
      from div_mul_cancel₀ _ r.ne']
  · rw [show K = exp (η*N) / symRadius c g W from rfl,div_mul_eq_mul_div,div_le_iff₀ r,one_mul]
    exact small

end RayForms
#print axioms RayForms.near_profile
