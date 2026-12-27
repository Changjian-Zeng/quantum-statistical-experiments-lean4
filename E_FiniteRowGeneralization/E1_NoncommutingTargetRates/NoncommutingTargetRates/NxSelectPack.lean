import NxSelectUnion

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert ChebyshevSelector

variable {W O I : Type} [Fintype W] [DecidableEq W] [Fintype O] [DecidableEq O]

theorem select_stack [Fintype I] (n : I → ℕ) (K : ∀ i, Fin (n i) → Matrix O W ℂ) :
    ∃ F : CPMap W O,
      F.krausSum = ∑ i, ∑ j, (K i j)ᴴ * K i j ∧
      ∀ k, ∃ i j, F.kraus k = K i j := by
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  let B := fun p : Σ i, Fin (n i) => K p.1 p.2
  refine ⟨⟨_,fun k => B (e k)⟩,?_,fun k => ⟨(e k).1,(e k).2,rfl⟩⟩
  exact (e.sum_comp (fun x => (B x)ᴴ * B x)).trans (Fintype.sum_sigma _)

theorem select_blocks [Fintype I] (B : I → CPMap W O) :
    ∃ F : CPMap W O, F.krausSum = ∑ i, (B i).krausSum ∧
      ∀ k, ∃ i j, F.kraus k = (B i).kraus j :=
  select_stack (fun i => (B i).krausLen) (fun i => (B i).kraus)

theorem select_join (A B : CPMap W O) (c : ℝ) (hc : 0 ≤ c)
    (he : A.krausSum + c • B.krausSum = 1) :
    ∃ F : CPTPMap W O, ∀ k, (∃ i, F.kraus k = A.kraus i) ∨
      (∃ j, F.kraus k = Real.sqrt c • B.kraus j) := by
  obtain ⟨F,hF,hk⟩ := select_union A B c hc
  exact ⟨⟨F,hF.trans he⟩,hk⟩

theorem select_pre (A : CPMap W O) {n : ℕ} (K : Fin n → QCert.Sq W)
    (Q E : QCert.Sq W) (he : A.krausSum * Q = E * Q) (hk : ∀ i, Q * K i = K i) :
    ∃ F : CPMap W O, F.krausSum = ∑ i, (K i)ᴴ * E * K i ∧
      ∀ k, ∃ i j, F.kraus k = A.kraus j * K i := by
  obtain ⟨F,hF,hk'⟩ := select_stack (fun _ : Fin n => A.krausLen)
    (fun i j => A.kraus j * K i)
  exact ⟨F,hF.trans (select_post_sum A K Q E he hk),hk'⟩

end NoncommutingTargetRates
