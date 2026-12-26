import QuantumCommon.LossMove
import QuantumCommon.LossTower
import QuantumCommon.OrderLossBasis

/-! A nonzero common range survives exact delivery with a nonorthogonal auxiliary. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

private theorem no_empty_output {ι ο : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] [IsEmpty ο] (Φ : CPTPMap ι ο) : False := by
  have hz (j) : Φ.kraus j = 0 := by
    ext x
    exact isEmptyElim x
  have ht : (0 : Matrix ι ι ℂ) = 1 := by
    simpa only [hz, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero] using
      Φ.trace_preserving
  exact zero_ne_one ht

/-- A positive output length forces a nonzero common range of the target
rows if the input rows share a direction, or if there are no input copies. -/
theorem exact_common_range_of_power {d e a n m : ℕ} [NeZero a]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hne : D 0 * D 1 ≠ 0)
    (hc : n = 0 ∨ ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x) (hm : 0 < m)
    (h : Exact (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    ∃ y, y ≠ 0 ∧ ∀ i, ∃ z, Y i *ᵥ z = y := by
  by_contra hn
  obtain ⟨Φ,he⟩ := h
  obtain ⟨S,hs⟩ := layer_support_pair X hx
  obtain ⟨T,ht⟩ := layer_support_pair Y hy
  have hu : ∃ r : ℕ, Nonempty (Fin n → Fin r) ∧
      ∃ (J : Matrix (Fin d) (Fin r) ℂ) (F : Fin 2 → Matrix (Fin d) (Fin r) ℂ),
        Jᴴ * J = 1 ∧ (∀ i, X i * F i = J) ∧
        ∀ x, (∀ i, ∃ z, X i *ᵥ z = x) → J *ᵥ (Jᴴ *ᵥ x) = x := by
    by_cases hx' : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x
    · obtain ⟨r,hr,J,F,hj,hf,hw⟩ := common_support_basis hx'
      exact ⟨r,⟨fun _ => ⟨0,hr⟩⟩,J,F,hj,hf,hw⟩
    · have heq := hc.resolve_right hx'
      subst n
      refine ⟨0,⟨id⟩,0,fun _ => 0,?_,fun i => Matrix.mul_zero _,?_⟩
      · ext i; exact Fin.elim0 i
      · intro x hw
        have eq : x = 0 := Classical.byContradiction fun hnx => hx' ⟨x,hnx,hw⟩
        rw [eq,mulVec_zero,mulVec_zero]
  obtain ⟨r,hr,J,F,hj,hf,hw⟩ := hu
  obtain ⟨b,hb,R,Z,H,c,C,hz⟩ := loss_frame_exists hd hne
  let _ : Nonempty (Fin n → Fin r) := hr
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let V : Matrix (Fin e) (Fin 0) ℂ := 0
  have hv : Vᴴ * V = 1 := by ext i; exact Fin.elim0 i
  have hg (i) : Y i * V = V := by simp [V]
  have ht' := layer_intersection (V := V) ht (by
    intro y hy'
    have eq : y = 0 := Classical.byContradiction fun hne' => hn ⟨y,hne',hy'⟩
    rw [eq,mulVec_zero,mulVec_zero])
  have hi := loss_tower hs hj hf (layer_intersection hs hw) hz n
  have ho := loss_tower ht hv (F := fun _ => V) hg ht' hz m
  have hm' := loss_transport Φ
    (fun i => (tensorPowerMat_posSemidef (hx i) n).kronecker (hd i)) hi ho he
  let _ : IsEmpty ((Fin m → Fin 0) × Fin b) :=
    ⟨fun x => Fin.elim0 (x.1 ⟨0,hm⟩)⟩
  exact no_empty_output (carry_channel Φ (layerPower J n ⊗ₖ Z 0)
    (layerPower V m ⊗ₖ Z 0) hi.2.2.1 ho.2.2.1 (fun j => (hm' 0 j).symm))

/-- Exact delivery with a nonorthogonal auxiliary preserves a nonzero
intersection of supports, regardless of the two system dimensions. -/
theorem exact_common_range {d e a n m : ℕ} [NeZero a]
    {X : Fin 2 → Matrix (Fin d) (Fin d) ℂ} {Y : Fin 2 → Matrix (Fin e) (Fin e) ℂ}
    {D : Fin 2 → Matrix (Fin a) (Fin a) ℂ}
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (hd : ∀ i, (D i).PosSemidef) (hne : D 0 * D 1 ≠ 0)
    (hc : ∃ x, x ≠ 0 ∧ ∀ i, ∃ z, X i *ᵥ z = x) (hm : 0 < m)
    (h : Exact (fun i => tensorPowerMat (X i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ D i)) :
    ∃ y, y ≠ 0 ∧ ∀ i, ∃ z, Y i *ᵥ z = y :=
  exact_common_range_of_power hx hy hd hne (.inr hc) hm h

end QuantumCommon
