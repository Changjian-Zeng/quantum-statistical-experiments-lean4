import QuantumCommon.ActiveUpper
import QuantumCommon.WalkExact

/-! The word criterion is exact when the auxiliary itself needs only
one quantum dimension. The optimal universal multiplier is the dimension
needed by the auxiliary alone. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder Kronecker
variable {σ : Type} {d a b k : ℕ} [NeZero d] [NeZero a]
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
    {p : σ → Fin a → ℂ}

theorem active_upper_exact (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosSemidef)
    (hb : ViaMemory 1 D D) :
    ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) ↔
      ∀ l : List σ, (l.map D).prod ≠ 0 →
        ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val) := by
  refine ⟨fun h l hn => word_subfamily_memory hx hd l hn h,fun h => ?_⟩
  simpa only [Nat.mul_one] using active_upper_memory_any (fun i => (hx i).posSemidef) hd hb h

theorem active_diagonal_one (hp : ∀ i j, 0 ≤ p i j) :
    ViaMemory 1 (fun i => diagonal (p i)) (fun i => diagonal (p i)) := by
  apply (memory_resolution_iff (NeZero.pos a)
    (fun i => Matrix.PosSemidef.diagonal (hp i))).mpr
  refine ⟨a,fun j => single j j 1,?_,?_,sum_single_one⟩
  · intro j i
    change single j j (1:ℂ) * diagonal (p i) = diagonal (p i) * single j j 1
    ext x y
    rw [mul_diagonal,diagonal_mul,Matrix.single_apply]
    split
    · rename_i h
      rw [← h.1,← h.2,mul_one,one_mul]
    · rw [zero_mul,mul_zero]
  · intro j
    change (single j j (1:ℂ)).rank ≤ 1
    have he : single j j (1:ℂ) = single j () (1:ℂ) * single () j (1:ℂ) := by simp
    rw [he]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (single j () (1:ℂ)))

theorem active_upper_diagonal (hx : ∀ i, (X i).PosDef) (hp : ∀ i j, 0 ≤ p i j) :
    ViaMemory k (fun i => X i ⊗ₖ diagonal (p i)) (fun i => X i ⊗ₖ diagonal (p i)) ↔
      ∀ l : List σ, (l.map (fun i => diagonal (p i))).prod ≠ 0 →
        ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val) :=
  active_upper_exact hx (fun i => Matrix.PosSemidef.diagonal (hp i)) (active_diagonal_one hp)

private def active_trivial (a : ℕ) : Fin a ≃ (Fin 1 × Fin a) where
  toFun j := (0,j)
  invFun j := j.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

omit [NeZero a] in
private theorem active_trivial_reindex (A : Matrix (Fin a) (Fin a) ℂ) :
    reindex (active_trivial a) (active_trivial a) A =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ A := by
  ext x y
  rw [reindex_apply,submatrix_apply,kroneckerMap_apply,Matrix.one_apply,
    ite_eq_left (Subsingleton.elim x.1 y.1),one_mul]
  rfl

theorem active_upper_factor_iff (hd : ∀ i, (D i).PosSemidef) :
    ViaMemory b D D ↔
      ∀ (n k : ℕ) [NeZero n] (Y : σ → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, (Y i).PosSemidef) →
      (∀ l : List σ, (l.map D).prod ≠ 0 →
        ViaMemory k (fun i : {s // s ∈ l} => Y i.val) (fun i : {s // s ∈ l} => Y i.val)) →
      ViaMemory (k*b) (fun i => Y i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i) := by
  refine ⟨fun hb _ _ _ _ hy h => active_upper_memory_any hy hd hb h,fun h => ?_⟩
  have hv := h 1 1 (fun _ => 1) (fun _ => Matrix.PosSemidef.one) (fun l _ => by
    apply (block_memory_iff (by decide : 0 < 1) (fun _ => Matrix.PosSemidef.one)).mpr
    exact fun E _ => by simpa using Matrix.rank_le_card_width E)
  rw [Nat.one_mul,memory_rank_iff] at hv
  rw [memory_rank_iff,rankExact_reindex (active_trivial a)]
  simpa only [active_trivial_reindex] using hv

end QuantumCommon
