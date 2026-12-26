import QuantumCommon.ActiveUpperExact
import QuantumCommon.ActiveWordBound

/-! A uniform finite length cutoff for the word test.
The alphabet need not be finite. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped Kronecker ComplexOrder
variable {σ : Type} {d a k b : ℕ} [NeZero d] [NeZero a]
    {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}

theorem active_upper_block_bounded (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hb : blockBound b D)
    (h : ∀ l : List σ, l.length ≤ b * d^2 → (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) := by
  classical
  apply active_upper_cover hx hd hb
  intro E he
  let Y := fun i : {s // D s * E ≠ 0} => X i.val
  obtain ⟨s,hsize,hs⟩ := memory_finite_labels (NeZero.pos d) Y
  apply (hs k).mp
  let t := s.image Subtype.val
  obtain ⟨l,hbnd,hn,hl⟩ := active_word_finset_bound (fun i => (hd i).isHermitian) he t
  have hlen : l.length ≤ b * d^2 :=
    hbnd.trans (Nat.mul_le_mul (hb _ he) (Finset.card_image_le.trans hsize))
  have hn' : (l.map D).prod ≠ 0 := fun hz => hn (by rw [hz,Matrix.zero_mul])
  obtain ⟨Φ,hr,hΦ⟩ := (memory_rank_iff _ _ _).mp (h l hlen hn')
  apply (memory_rank_iff _ _ _).mpr
  refine ⟨Φ,hr,fun i => ?_⟩
  have ht : i.val.val ∈ t := Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩
  exact hΦ ⟨i.val.val,hl _ ht i.val.property⟩

theorem active_upper_bounded (hx : ∀ i, (X i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (h : ∀ l : List σ, l.length ≤ a * d^2 → (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*a) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
  active_upper_block_bounded hx hd (fun E _ => by simpa using Matrix.rank_le_card_width E) h

theorem active_upper_memory_bounded (hx : ∀ i, (X i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hb : ViaMemory b D D)
    (h : ∀ l : List σ, l.length ≤ b * d^2 → (l.map D).prod ≠ 0 →
      ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val)) :
    ViaMemory (k*b) (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) :=
  active_upper_block_bounded hx hd ((block_memory_iff (NeZero.pos a) hd).mp hb) h

theorem active_upper_exact_bounded (hx : ∀ i, (X i).PosDef)
    (hd : ∀ i, (D i).PosSemidef) (hb : ViaMemory 1 D D) :
    ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i) ↔
      ∀ l : List σ, l.length ≤ d^2 → (l.map D).prod ≠ 0 →
        ViaMemory k (fun i : {s // s ∈ l} => X i.val) (fun i : {s // s ∈ l} => X i.val) := by
  refine ⟨fun h l _ hn => word_subfamily_memory hx hd l hn h,fun h => ?_⟩
  simpa only [Nat.mul_one] using active_upper_memory_bounded
    (fun i => (hx i).posSemidef) hd hb (fun l hl => h l (by simpa using hl))

end QuantumCommon
