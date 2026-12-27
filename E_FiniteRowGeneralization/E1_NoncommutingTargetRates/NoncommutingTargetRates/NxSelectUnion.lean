import NxSelectGroup

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert ChebyshevSelector

variable {W O : Type} [Fintype W] [DecidableEq W] [Fintype O] [DecidableEq O]

theorem select_union (A B : CPMap W O) (c : ℝ) (hc : 0 ≤ c) :
    ∃ F : CPMap W O, F.krausSum = A.krausSum + c • B.krausSum ∧
      ∀ k, (∃ i, F.kraus k = A.kraus i) ∨
      (∃ j, F.kraus k = Real.sqrt c • B.kraus j) := by
  let e := (Fintype.equivFin (Fin A.krausLen ⊕ Fin B.krausLen)).symm
  let K := Sum.elim A.kraus (fun j => Real.sqrt c • B.kraus j)
  let G : CPMap W O := ⟨_,fun k => K (e k)⟩
  have hg : G.krausSum = A.krausSum + c • B.krausSum := by
    have hh := e.sum_comp (fun i => (K i)ᴴ * K i)
    rw [Fintype.sum_sum_type] at hh
    refine hh.trans ?_
    dsimp only [K,Sum.elim_inl,Sum.elim_inr,CPMap.krausSum]
    simp only [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt hc,smul_sum]
  refine ⟨G,hg,fun k => ?_⟩
  change (∃ i, K (e k) = A.kraus i) ∨ (∃ j, K (e k) = Real.sqrt c • B.kraus j)
  cases e k with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

theorem select_post_sum (A : CPMap W O) {n : ℕ} (K : Fin n → Sq W)
    (Q E : Sq W) (he : A.krausSum * Q = E * Q) (hk : ∀ i, Q * K i = K i) :
    (∑ i, ∑ j, (A.kraus j * K i)ᴴ * (A.kraus j * K i)) = ∑ i, (K i)ᴴ * E * K i := by
  refine sum_congr rfl fun i _ => ?_
  have hh : A.krausSum * K i = E * K i := by
    conv_lhs => rw [← hk i,← Matrix.mul_assoc,he,Matrix.mul_assoc,hk i]
  rw [Matrix.mul_assoc,← hh]
  simp only [CPMap.krausSum,Matrix.sum_mul,Matrix.mul_sum,conjTranspose_mul,Matrix.mul_assoc]

end NoncommutingTargetRates
