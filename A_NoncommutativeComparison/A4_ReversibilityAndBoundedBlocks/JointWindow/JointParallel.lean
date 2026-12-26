import ReturnImage
import Window

noncomputable section
namespace LieMemory
open Matrix QuantumCommon BlockDiagMemory
open scoped Kronecker

variable {h d f k l b n m t u : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
    {A : Fin h → Space b} {aux : Bool}

section
variable {ι ο α β τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq ο] [DecidableEq β] in
theorem parallel_rank (M : Matrix ο ι ℂ) (N : Matrix β α ℂ) :
    (M ⊗ₖ N).rank ≤ M.rank * N.rank := by
  obtain ⟨r,hr,P,R,_,hM,_⟩ := gap_range_rank M
  obtain ⟨s,hs,Q,S,_,hN,_⟩ := gap_range_rank N
  refine le_trans ?_ (Nat.mul_le_mul hr hs)
  rw [hM,hN,mul_kronecker_mul]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (by simp))

theorem parallel_tensor {P : τ → Matrix ι ι ℂ} {Q : τ → Matrix ο ο ℂ}
    {R : τ → Matrix α α ℂ} {S : τ → Matrix β β ℂ} (F : RankExact k P Q) (G : RankExact l R S) :
    RankExact (k*l) (fun i => P i ⊗ₖ R i) (fun i => Q i ⊗ₖ S i) := by
  obtain ⟨Φ,hk,hΦ⟩ := F
  obtain ⟨Ψ,hl,hΨ⟩ := G
  refine ⟨kronChannel Φ Ψ,fun j => ?_,fun i => by rw [kron_apply,hΦ i,hΨ i]⟩
  exact (parallel_rank _ _).trans (Nat.mul_le_mul
    (hk (finProdFinEquiv.symm j).1) (hl (finProdFinEquiv.symm j).2))
end

theorem parallel_plain (F : RankExact k (copies X n) (copies Y m))
    (G : RankExact l (copies X t) (copies Y u)) :
    RankExact (k*l) (copies X (n+t)) (copies Y (m+u)) := by
  obtain ⟨Φ,hr,hΦ⟩ := parallel_tensor F G
  refine ⟨relabel (splitWord (Fin d) n t) (splitWord (Fin f) m u) Φ,
    fun j => (rank_submatrix_le (Φ.kraus j) _ _).trans (hr j),fun i => ?_⟩
  dsimp only [copies] at hΦ ⊢
  rw [tensor_split,tensor_split (Y i),relabel_apply,hΦ i]

def splitWithAux (d b n t : ℕ) :
    (Word d (n+t) × Fin b) ≃ ((Word d n × Fin b) × Word d t) where
  toFun x := (((splitWord (Fin d) n t x.1).1,x.2),(splitWord (Fin d) n t x.1).2)
  invFun y := ((splitWord (Fin d) n t).symm (y.1.1,y.2),y.1.2)
  left_inv x := by simp
  right_inv y := by simp

theorem tensor_split_aux (P : Space d) (B : Space b) (n t : ℕ) :
    tensorPowerMat P (n+t) ⊗ₖ B =
      ((tensorPowerMat P n ⊗ₖ B) ⊗ₖ tensorPowerMat P t).submatrix
        (splitWithAux d b n t) (splitWithAux d b n t) := by
  ext x y
  rw [tensor_split]
  simp only [kronecker_apply,submatrix_apply,splitWithAux,Equiv.coe_fn_mk]
  exact mul_right_comm _ _ _

theorem parallel_aux (F : RankExact k (fun i => copies X n i ⊗ₖ A i)
      (fun i => copies Y m i ⊗ₖ A i))
    (G : RankExact l (copies X t) (copies Y u)) :
    RankExact (k*l) (fun i => copies X (n+t) i ⊗ₖ A i)
      (fun i => copies Y (m+u) i ⊗ₖ A i) := by
  obtain ⟨Φ,hr,hΦ⟩ := parallel_tensor F G
  refine ⟨relabel (splitWithAux d b n t) (splitWithAux f b m u) Φ,
    fun j => (rank_submatrix_le (Φ.kraus j) _ _).trans (hr j),fun i => ?_⟩
  dsimp only [copies] at hΦ ⊢
  rw [tensor_split_aux,tensor_split_aux (Y i),relabel_apply,hΦ i]

theorem cross_append (F : Cross aux X Y n m k)
    (G : RankExact l (copies X t) (copies Y u)) (hl : 0 < l) :
    Cross aux X Y (n+t) (m+u) (k*l) := by
  refine ⟨Nat.mul_pos F.1 hl,?_⟩
  rcases F.2 with g | ⟨eq,a,B,hB,g⟩
  · exact Or.inl (parallel_plain g G)
  · exact Or.inr ⟨eq,a,B,hB,parallel_aux g G⟩

end LieMemory
