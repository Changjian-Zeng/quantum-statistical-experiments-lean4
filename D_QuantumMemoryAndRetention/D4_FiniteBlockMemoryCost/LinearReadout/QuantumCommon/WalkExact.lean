import QuantumCommon.ArcExact
import QuantumCommon.WalkTransfer

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory CatalystCenterPetz
open scoped ComplexOrder MatrixOrder Kronecker
variable {d a k : ℕ} {σ : Type}
  {X : σ → Matrix (Fin d) (Fin d) ℂ} {D : σ → Matrix (Fin a) (Fin a) ℂ}
  {E P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin a) (Fin a) ℂ}
  {K : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ}

/-- A nonzero ordered product suffices. No individual auxiliary row is
required to be invertible and there need not be a common support vector. -/
theorem common_word_memory_cancel [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosSemidef)
    (w : List σ) (hw : ∀ i, i ∈ w) (hn : (w.map D).prod ≠ 0)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ViaMemory k X X := by
  obtain ⟨m,hm,B,hb,h'⟩ := walk_lift_family hx hd w hn h
  let _ : NeZero m := ⟨hm.ne'⟩
  exact walk_recover hx w hw (faithful_memory_cancel (X := walkSuffix X w)
    (fun s => walk_gram_pd hx s.val) hb h')

theorem word_subfamily_memory [NeZero d] [NeZero a]
    (hx : ∀ i, (X i).PosDef) (hd : ∀ i, (D i).PosSemidef)
    (w : List σ) (hn : (w.map D).prod ≠ 0)
    (h : ViaMemory k (fun i => X i ⊗ₖ D i) (fun i => X i ⊗ₖ D i)) :
    ViaMemory k (fun i : {x // x ∈ w} => X i.val) (fun i : {x // x ∈ w} => X i.val) := by
  let X' := fun i : {x // x ∈ w} => X i.val
  let D' := fun i : {x // x ∈ w} => D i.val
  have hn' : (w.attach.map D').prod ≠ 0 := by simpa [D'] using hn
  apply common_word_memory_cancel (X := X') (D := D') (fun i => hx i.val)
    (fun i => hd i.val) w.attach (fun i => List.mem_attach _ i) hn'
  obtain ⟨Φ,hr,hc⟩ := (memory_rank_iff _ _ _).mp h
  exact (memory_rank_iff _ _ _).mpr ⟨Φ,hr,fun i => hc i.val⟩

end QuantumCommon
