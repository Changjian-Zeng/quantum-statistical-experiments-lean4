import QuantumCommon.ActiveUpperCore
import QuantumCommon.ActiveWord

/-! A single word suffices on each auxiliary summand. For an infinite
family it suffices to visit a finite set spanning the active system rows. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder
variable {σ : Type} {d a k b : ℕ} [NeZero d] [NeZero a]
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}

theorem active_upper_block [Fintype σ] (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hb : blockBound b D)
    (h : ∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) := by
  apply active_upper_cover hx hd hb
  intro E he
  obtain ⟨l,hn,hl⟩ := active_word hd he
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (h l hn)
  exact (memory_rank_iff _ _ _).mpr ⟨Φ,hr,fun i => hΦ ⟨i.val,hl _ i.property⟩⟩

theorem active_upper [Fintype σ] (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef)
    (h : ∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*a) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
  active_upper_block hx hd (fun E _ => by simpa using Matrix.rank_le_card_width E) h

theorem active_upper_memory [Fintype σ] (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hb : ViaMemory b D D)
    (h : ∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
  active_upper_block hx hd ((block_memory_iff (NeZero.pos a) hd).mp hb) h

theorem active_upper_block_any (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hb : blockBound b D)
    (h : ∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) := by
  classical
  apply active_upper_cover hx hd hb
  intro E he
  let Y := fun i : {s // D s * E ≠ 0} => X i.val
  obtain ⟨s,_,hs⟩ := memory_finite_labels (NeZero.pos d) Y
  apply (hs k).mp
  let t := s.image Subtype.val
  obtain ⟨l,hn,hl⟩ := active_word_finset (fun i => (hd i).isHermitian) he t
  have hn' : (l.map D).prod ≠ 0 := fun hz => hn (by rw [hz,Matrix.zero_mul])
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (h l hn')
  apply (memory_rank_iff _ _ _).mpr
  refine ⟨Φ,hr,fun i => ?_⟩
  have ht : i.val.val ∈ t := Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩
  exact hΦ ⟨i.val.val,hl _ ht i.val.property⟩

theorem active_upper_any (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (h : ∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*a) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
  active_upper_block_any hx hd (fun E _ => by simpa using Matrix.rank_le_card_width E) h

theorem active_upper_memory_any (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hb : ViaMemory b D D)
    (h : ∀ l : List σ, (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
  active_upper_block_any hx hd ((block_memory_iff (NeZero.pos a) hd).mp hb) h

end QuantumCommon
