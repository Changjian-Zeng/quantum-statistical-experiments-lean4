import ScorePieces

noncomputable section
namespace FlagOrder
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem closed_order {D : Type} [AddCommGroup D] [Module ℝ D] {Q : Set D} (h : Complete Q) :
    Weak (insert 0 Q) := by
  refine ⟨Set.mem_insert _ _,?_,?_,?_⟩
  · rintro x y (rfl|p) (rfl|q)
    · simp
    · simpa using (Set.mem_insert_of_mem (0:D) q)
    · simpa using (Set.mem_insert_of_mem (0:D) p)
    exact Or.inr (h.1.add p q)
  · rintro r x hr (rfl|p)
    · simp
    exact Or.inr (h.1.scale hr p)
  intro x
  by_cases e : x = 0
  · exact Or.inl (Or.inl e)
  exact (h.2 x e).imp Or.inr Or.inr

def Small (t : Trial I O) := Fintype.card t.R ≤ (Fintype.card (I × Bool))^2+1

theorem restrict_test {Q : Set (Values O)} (h : Complete Q) (t : Trial I O)
    (n : test X Y U V t ∉ Q) : ∃ r : Trial I O, Small r ∧ test X Y U V r ∉ Q := by
  classical
  let v := data t.K (fun _ => 1)
  obtain ⟨s,a,p,e,cmp,sz⟩ := sparsify (closed_order h) v (branch X Y t) (by
    intro S g hg zero
    have b := congrArg Prod.snd zero
    simp only [v,Prod.snd_sum,Prod.smul_snd,data,smul_eq_mul,mul_one,Prod.snd_zero] at b
    have k := (Finset.sum_eq_zero_iff_of_nonneg hg).mp b
    exact Finset.sum_eq_zero fun i hi => by rw [k i hi,zero_smul])
  have m := (totals _ _ _ _ e).1.trans t.tp
  let r := reduce t s a p m
  refine ⟨r,?_,fun b => n ?_⟩
  · change Fintype.card s ≤ _
    rw [Fintype.card_coe]
    rwa [effect_size] at sz
  rw [expand] at b ⊢
  rw [shrink] at b
  rcases cmp with eq|gt
  · rw [sub_eq_zero.mp eq]
    exact b
  have j := h.1.add gt b
  rwa [sub_add_sub_cancel] at j

def Criterion (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ Q : Set (Values O), Complete Q → ∃ t : Trial I O, Small t ∧ test X Y U V t ∉ Q

theorem test_iff : Pass X Y U V ↔ Criterion X Y U V := by
  constructor
  · intro h Q q
    obtain ⟨t,n⟩ := h Q q
    exact restrict_test q t n
  intro h Q q
  obtain ⟨t,_,n⟩ := h Q q
  exact ⟨t,n⟩

end FlagOrder
