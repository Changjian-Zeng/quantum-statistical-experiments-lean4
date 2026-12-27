import CbsBound

/-! The operational statements on feasible blocks for finite experiments. -/
namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory CatalyticStructure QCert CatalystCenterPetz
open scoped ENNReal

variable {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {X : T → Sq I} {Y : T → Sq D}

open scoped MatrixOrder ComplexOrder Kronecker

/-- At zero total cost the family is constant, so it can be prepared
independently and then traced out. The reverse implication uses dimension one. -/
theorem zero_cost_iff [Nonempty T] {n m : ℕ} :
    BoundedBlocks X Y 0 n m ↔ plainBlocks X Y n m := by
  constructor
  · rintro ⟨G,_,_,K,hk,_,⟨C,⟨d,hd,_,c,hc,hC⟩,hC0⟩,hf⟩
    have hc1 : c = 1 := by
      refine le_antisymm ?_ hc.1.1
      by_contra! h
      have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
      have hpos := add_pos_of_nonneg_of_pos (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hd')
        (Real.logb_pos (by norm_num : (1:ℝ) < 2) h)
      exact hpos.not_ge (hC ▸ hC0)
    have hle (i j : T) : K i ≤ K j := by simpa [hc1] using hc.1.2 i j
    obtain ⟨i⟩ := ‹Nonempty T›
    have he : K = fun _ => K i := funext (fun j => le_antisymm (hle j i) (hle i j))
    have hp : Exact (fun j => tensorPowerMat (X j) n)
        (fun j => tensorPowerMat (X j) n ⊗ₖ K j) := by
      conv_rhs => rw [he]
      exact append_state _ (hk i)
    exact exact_trans hp (exact_trans hf
      (exact_drop (fun j => tensorPowerMat (Y j) m) K (fun j => (hk j).2)))
  · intro h
    let K : T → Sq Unit := fun _ => 1
    have hc : AuxiliaryCost K 0 := by
      refine ⟨1,by decide,?_,1,⟨⟨le_rfl,?_⟩,fun _ hr => hr.1⟩,by simp⟩
      · intro i
        have hs : IsQuantumState (K i) := ⟨PosSemidef.one,by simp [K]⟩
        have hd := Submodule.finrank_le (LinearMap.range (K i).mulVecLin)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unit] at hd
        exact le_antisymm hd (support_positive hs)
      · intro i j
        simp [K]
    exact ⟨Unit,inferInstance,inferInstance,K,fun _ => ⟨PosSemidef.one,by simp [K]⟩,
      fun _ _ => rfl,⟨0,hc,le_rfl⟩,exact_kron h (exact_id K)⟩

/-- At the common finite positive rate, attainment is tested separately in
each class. Finite generation here is Mathlib's additive submonoid property. -/
theorem critical_blocks [Fintype T] [Nonempty T] [Nonempty D]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < asymptoticRateOf (plainBlocks X Y))
    (ht : asymptoticRateOf (plainBlocks X Y) ≠ ⊤) :
    asymptoticRateOf (commonCatalyticBlocks X Y) = asymptoticRateOf (plainBlocks X Y) ∧
    (Attained (plainBlocks X Y) ↔
      (blockMonoid _ (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))).FG) ∧
    (Attained (plainBlocks X Y) ↔ PeriodData (plainBlocks X Y)) ∧
    (Attained (commonCatalyticBlocks X Y) ↔ (blockMonoid _ (common_stable hx hy)).FG) ∧
    (Attained (commonCatalyticBlocks X Y) ↔ PeriodData (commonCatalyticBlocks X Y)) ∧
    (Attained (commonCatalyticBlocks X Y) → UniformCover X Y) := by
  have h := common_rate_eq_plain hx hy
  have hc : 0 < asymptoticRateOf (commonCatalyticBlocks X Y) := h.symm ▸ hr
  have hf : asymptoticRateOf (commonCatalyticBlocks X Y) ≠ ⊤ := h.symm ▸ ht
  obtain ⟨a,b⟩ := ordinary_structure hx hy hr ht
  obtain ⟨c,d,_⟩ := catalytic_structure hx hy hc hf
  exact ⟨h,a,b,c,d,uniform_cover hx hy hc⟩

/-- Positive reduced rational slopes. The three witnesses are positive in
both coordinates. The catalytic family can be chosen before the length. -/
theorem rational_blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    (EventuallyFloor (plainBlocks X Y) ((p:ℝ) / q) ↔ TwoTests (plainBlocks X Y) p q) ∧
    (EventuallyFloor (commonCatalyticBlocks X Y) ((p:ℝ) / q) ↔
      TwoTests (commonCatalyticBlocks X Y) p q) ∧
    (TwoTests (commonCatalyticBlocks X Y) p q ↔
      SingleFamily X Y (fun H => TwoTests H p q)) ∧
    (EventuallyFloor (commonCatalyticBlocks X Y) ((p:ℝ) / q) ↔
      SingleFamily X Y (fun H => EventuallyFloor H ((p:ℝ) / q))) :=
  ⟨ordinary_floor hx hy hp hq hc,catalytic_floor hx hy hp hq hc⟩

end CriticalBlockStructure
