import QuantumCommon.IndexEntireFrameShort

/-! Finite-dimensionality of the auxiliary lets a finite set of constraints
recover the support intersection of an arbitrary family. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {K τ : Type} [Fintype K] [DecidableEq K] {D : τ → Sq K}

theorem index_substitute_intersect_all (i : τ) (hd : ∀ t, IsQuantumState (D t)) :
    ∃ M : Sq K, M.PosSemidef ∧ indexSubstitute D i M ∧
      (∀ j, supportedIn M (D j)) ∧
      ∀ C : Sq K, C.PosSemidef → (∀ j, supportedIn C (D j)) → supportedIn C M := by
  classical
  let P : ℕ → Prop := fun r => ∃ A : Sq K, A.rank = r ∧ A.PosSemidef ∧
    indexSubstitute D i A ∧ ∀ C : Sq K, C.PosSemidef →
      (∀ j, supportedIn C (D j)) → supportedIn C A
  have hp : ∃ r, P r := by
    obtain ⟨A,ha,hA,_,_,hg⟩ := index_substitute_intersect i hd ∅
    exact ⟨A.rank,A,rfl,ha,hA,fun C hc hl => hg C hc (hl i) (fun j _ => hl j)⟩
  obtain ⟨M,hm,hM,hs,hg⟩ := Nat.find_spec hp
  refine ⟨M,hM,hs,?_,hg⟩
  intro j
  obtain ⟨N,hn,hMN,_,hjN,he,_⟩ := profile_zero_short hM (hd j).1
  have hx : P N.rank :=
    ⟨N,rfl,hn,index_substitute_short j hd hM hs hn hMN hjN he,fun C hc hl =>
      index_short_domain hM (hd j).1 hn hMN hjN he hc (hg C hc hl) (hl j)⟩
  have hl := domain_range hn hM (domain_of_le hMN)
  have hr : N.rank = M.rank := le_antisymm (Submodule.finrank_mono hl)
    (hm.trans_le (Nat.find_min' hp hx))
  apply domain_trans _ hjN
  exact domain_of_range hM hn (Submodule.eq_of_le_of_finrank_eq hl hr).symm.le

end QuantumCommon
