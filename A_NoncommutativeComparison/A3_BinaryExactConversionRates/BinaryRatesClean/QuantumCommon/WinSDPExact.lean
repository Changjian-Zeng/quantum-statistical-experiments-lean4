import QuantumCommon.WinSDPLimit
import QuantumCommon.WinSDPJoin
import QuantumCommon.WinSDPClosed
import QuantumCommon.WinSDPCompact

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}


/-- Every grid may start with a different feasible matrix. The compressed
    spaces, states, embeddings and scale are fixed for this equivalence. -/
theorem winSDP_exact (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) :
    (∃ Ψ, WinMeets u v Ψ c) ↔
      ∀ N : ℕ, 2 ≤ N → ∃ C, WinSDP u v c (winNetNat N) C := by
  classical
  constructor
  · rintro ⟨Ψ,h⟩ N hn
    refine ⟨_,winSDP_iff.mpr ⟨Ψ,rfl,h.1,fun q hq => ?_⟩⟩
    obtain ⟨hl,hu,he⟩ := winNetNat_good hn q hq
    exact h.2.2 _ hl.le hu.le he
  · intro h
    let T := fun n : ℕ => {C | WinSDP u v c (winNetNat (n+2)) C}
    have he := winSDP_compact (I := u.W) (J := v.W)
    obtain ⟨C,_,hC⟩ := he.inter_iInter_nonempty T
      (fun n => winSDP_closed u v c (winNetNat (n+2))) (by
        intro S
        obtain ⟨C,hC⟩ := winSDP_join u v c h (insert 0 S)
        have ho := hC 0 (Finset.mem_insert_self _ _)
        refine ⟨C,⟨ho.1,ho.2.1⟩,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
        exact hC n (Finset.mem_insert_of_mem hn))
    obtain ⟨Ψ,_,hΨ⟩ := winSDP_same hx hy u v hc (C := C) (by
      intro N hN
      have h' : WinSDP u v c (winNetNat (N-2+2)) C := Set.mem_iInter.mp hC (N-2)
      rwa [Nat.sub_add_cancel hN] at h')
    exact ⟨Ψ,hΨ⟩

theorem winSDP_obstruction (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) (hc : 1 ≤ c) :
    (¬ ∃ Ψ, WinMeets u v Ψ c) ↔
      ∃ N : ℕ, 2 ≤ N ∧ ∀ C, ¬ WinSDP u v c (winNetNat N) C := by
  rw [winSDP_exact hx hy u v hc]
  push Not
  rfl

end QuantumCommon
