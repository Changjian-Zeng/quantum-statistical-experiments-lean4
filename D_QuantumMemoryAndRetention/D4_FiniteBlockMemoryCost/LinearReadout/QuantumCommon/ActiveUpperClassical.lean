import QuantumCommon.ActiveUpperColumn
import QuantumCommon.ActiveUpperBound

/-! The column criterion works for singular system rows as well.
Take a diagonal block of each term of the joint resolution. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker ComplexOrder
variable {σ : Type} {d a k : ℕ}
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {p : σ → Fin a → ℂ}

private theorem active_column_commute {A : Matrix (Fin d) (Fin d) ℂ} {q : Fin a → ℂ}
    {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}
    (hc : K * (A ⊗ₖ diagonal q) = (A ⊗ₖ diagonal q) * K) {j} (hj : q j ≠ 0) :
    let B := K.submatrix (fun i => (i,j)) (fun i => (i,j))
    B * A = A * B := by
  let B := K.submatrix (fun i => (i,j)) (fun i => (i,j))
  ext x y
  have h := congrArg (fun M => M (x,j) (y,j)) hc
  have h₁ : (K * (A ⊗ₖ diagonal q)) (x,j) (y,j) = (B * A) x y * q j := by
    simp [B,Matrix.mul_apply,Fintype.sum_prod_type,diagonal_apply,Finset.sum_mul,mul_assoc]
  have h₂ : ((A ⊗ₖ diagonal q) * K) (x,j) (y,j) = (A * B) x y * q j := by
    simp [B,Matrix.mul_apply,Fintype.sum_prod_type,diagonal_apply,Finset.sum_mul,mul_assoc]
    exact Finset.sum_congr rfl fun t _ => by ring
  exact mul_right_cancel₀ hj (h₁.symm.trans (h.trans h₂))

variable [NeZero d] [NeZero a]

theorem active_column_memory (hx : ∀ i, (X i).PosSemidef) (hp : ∀ i j, 0 ≤ p i j)
    (h : ViaMemory k (fun i => X i ⊗ₖ diagonal (p i)) (fun i => X i ⊗ₖ diagonal (p i)))
    (j : Fin a) :
    ViaMemory k (fun i : {s // p s j ≠ 0} => X i.val)
                (fun i : {s // p s j ≠ 0} => X i.val) := by
  obtain ⟨m,L,hs,hr,_,_,hc⟩ := memory_projections _
    (fun i => (hx i).kronecker (Matrix.PosSemidef.diagonal (hp i))) h
  let e : Fin d → Fin d × Fin a := fun i => (i,j)
  apply (memory_resolution_iff (NeZero.pos d)
    (fun i : {s // p s j ≠ 0} => hx i.val)).mpr
  refine ⟨m,fun t => (L t).submatrix e e,?_,?_,?_⟩
  · exact fun t i => active_column_commute (hc t i.val) i.property
  · exact fun t => (rank_submatrix_le (L t) e e).trans (hr t)
  · ext x y
    have hh := congrArg (fun M => M (x,j) (y,j)) hs
    simpa [e,Matrix.sum_apply,Matrix.one_apply] using hh

theorem active_upper_diagonal_psd (hx : ∀ i, (X i).PosSemidef) (hp : ∀ i j, 0 ≤ p i j) :
    ViaMemory k (fun i => X i ⊗ₖ diagonal (p i)) (fun i => X i ⊗ₖ diagonal (p i)) ↔
      ∀ l : List σ, (l.map (fun i => diagonal (p i))).prod ≠ 0 →
        ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val) := by
  constructor
  · intro h l hn
    obtain ⟨j,hj⟩ := (active_diagonal_word p l).mp hn
    obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (active_column_memory hx hp h j)
    exact (memory_rank_iff _ _ _).mpr ⟨Φ,hr,fun i => hΦ ⟨i.val,hj _ i.property⟩⟩
  · intro h
    simpa only [Nat.mul_one] using active_upper_memory_any hx
      (fun i => Matrix.PosSemidef.diagonal (hp i)) (active_diagonal_one hp) h

theorem active_upper_columns_psd (hx : ∀ i, (X i).PosSemidef) (hp : ∀ i j, 0 ≤ p i j) :
    ViaMemory k (fun i => X i ⊗ₖ diagonal (p i)) (fun i => X i ⊗ₖ diagonal (p i)) ↔
      ∀ j, ViaMemory k (fun i : {s // p s j ≠ 0} => X i.val)
                       (fun i : {s // p s j ≠ 0} => X i.val) := by
  refine ⟨active_column_memory hx hp,fun h => (active_upper_diagonal_psd hx hp).mpr ?_⟩
  intro l hn
  obtain ⟨j,hj⟩ := (active_diagonal_word p l).mp hn
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (h j)
  exact (memory_rank_iff _ _ _).mpr ⟨Φ,hr,fun i => hΦ ⟨i.val,hj _ i.property⟩⟩

theorem active_upper_diagonal_bounded (hx : ∀ i, (X i).PosSemidef) (hp : ∀ i j, 0 ≤ p i j) :
    ViaMemory k (fun i => X i ⊗ₖ diagonal (p i)) (fun i => X i ⊗ₖ diagonal (p i)) ↔
      ∀ l : List σ, l.length ≤ d^2 → (l.map (fun i => diagonal (p i))).prod ≠ 0 →
        ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val) := by
  refine ⟨fun h l _ hn => (active_upper_diagonal_psd hx hp).mp h l hn,fun h => ?_⟩
  simpa only [Nat.mul_one] using active_upper_memory_bounded hx
    (fun i => Matrix.PosSemidef.diagonal (hp i)) (active_diagonal_one hp)
    (fun l hl => h l (by simpa using hl))

end QuantumCommon
