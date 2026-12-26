import PhaseRateCancelSame
import QuantumCommon.MeanBlockDomainWitness

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert WordFixed
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I G H : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    {D : Fin 2 → Sq H} {n m : ℕ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

include hz hy

theorem repeated_target (eq : Z 0 = Z 1) (h : overlapBlocks Z B n m) (hm : 0 < m) :
    B 0 = B 1 := by
  have sub (i : Fin 2) : LinearMap.range (Z i).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin := by
    fin_cases i
    · exact le_rfl
    · exact le_of_eq (congrArg (fun X : Sq I => LinearMap.range X.mulVecLin) eq.symm)
  have sup (i : Fin 2) : supportedIn (Z i) (Z 0) := domain_of_range (hz i).1 (hz 0).1 (sub i)
  have a := anchored_aux hz hy 0 sub h
  obtain ⟨L,f,d,A,p,ha,u,v⟩ := frame_rebase_cut 0 hz sup
  obtain ⟨M,g,w,C,t,hc,y,z⟩ := frame_rebase_cut 0 hy (mean_domain_anchor 0 hz hy sup hm a)
  obtain ⟨P,pu⟩ := u
  have x : A 1 = A 0 := by rw [← pu 0,← pu 1,eq]
  have b := mean_anchor_bound 0 1 p t (ha 1).1 (hc 1).1 (mean_anchor_transport v a y)
  rw [(mean_pair_state_eq p (ha 0).2 (ha 1)).mpr x,one_pow] at b
  have c : C 1 = C 0 := by
    apply (mean_pair_state_eq t (hc 0).2 (hc 1)).mp
    refine le_antisymm (le_of_not_gt fun lt => ?_) (mean_pair_state t (hc 0).2 (hc 1))
    exact b.not_gt (one_lt_pow₀ lt hm.ne')
  obtain ⟨T,zt⟩ := z
  rw [← zt 0,← zt 1,c]

theorem repeated_cancel_ratio (eq : Z 0 = Z 1) (h : overlapBlocks Z B n m)
    (hn : 0 < n) (r : ℝ) (nn : 0 ≤ r) (lt : r < (m:ℝ)/n) :
    EventuallyFloor (plainBlocks Z B) r := by
  have hm : 0 < (m : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hn : 0 < (n:ℝ))).mp
    (nn.trans_lt lt)
  have e := repeated_target hz hy eq h (by exact_mod_cast hm)
  exact ⟨0,fun k _ => repeated_blocks hz hy e k _⟩

end ArcRates
#print axioms ArcRates.repeated_target
#print axioms ArcRates.repeated_cancel_ratio