import QuantumCommon.ActiveWordBound

/-! The word test admits a uniform cutoff even for infinite label types. -/
noncomputable section
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker

variable {σ : Type} {d a b k : ℕ}
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
    {E : Matrix (Fin a) (Fin a) ℂ}

private theorem active_product_mem (he : E ∈ rowComm D)
    (w : List σ) (hn : (w.map D).prod * E ≠ 0) : ∀ i ∈ w, D i * E ≠ 0 := by
  have hc (l : List σ) : E * (l.map D).prod = (l.map D).prod * E := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact Commute.mul_right (he i) ih
  induction w with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc] at hn
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · intro hzero
      apply hn
      rw [← hc, ← Matrix.mul_assoc, hzero, Matrix.zero_mul]
    · exact ih (fun hz => hn (by rw [hz, Matrix.mul_zero])) j h

theorem active_word_test_iff [NeZero d] [NeZero a]
    (hd : ∀ i, (D i).PosSemidef) (hb : blockBound b D) :
    (∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) ↔
    ∀ l : List σ, l.length ≤ b * d^2 → (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val) := by
  classical
  refine ⟨fun h l _ => h l, fun h w hn => ?_⟩
  obtain ⟨S⟩ := exists_starSubalgSkeleton (NeZero.pos a)
    (rowComm_subalg (fun i => (hd i).isHermitian))
  obtain ⟨j, hj⟩ : ∃ j, (w.map D).prod * S.p j ≠ 0 := by
    by_contra! hz
    apply hn
    calc
      _ = (w.map D).prod * (∑ i, S.p i) := by rw [S.p_sum, Matrix.mul_one]
      _ = 0 := by rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun i _ => hz i
  let Y := fun i : {s // s ∈ w} => X i.val
  obtain ⟨s, hs, hm⟩ := memory_finite_labels (NeZero.pos d) Y
  apply (hm k).mp
  let t := s.image Subtype.val
  obtain ⟨l, hlen, hne, hmem⟩ :=
    active_word_finset_bound (fun i => (hd i).isHermitian) (S.p_min j) t
  have hl : l.length ≤ b * d^2 :=
    hlen.trans (Nat.mul_le_mul (hb _ (S.p_min j)) (Finset.card_image_le.trans hs))
  have hn' : (l.map D).prod ≠ 0 := fun hz => hne (by rw [hz, Matrix.zero_mul])
  obtain ⟨Φ, hr, hΦ⟩ := (memory_rank_iff _ _ _).mp (h l hl hn')
  apply (memory_rank_iff _ _ _).mpr
  refine ⟨Φ, hr, fun i => ?_⟩
  have hi : i.val.val ∈ t := Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩
  exact hΦ ⟨i.val.val, hmem _ hi (active_product_mem (S.p_min j).1.1 w hj _ i.val.property)⟩

end QuantumCommon
