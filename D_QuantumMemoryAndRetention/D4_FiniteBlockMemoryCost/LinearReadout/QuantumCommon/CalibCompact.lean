import QuantumCommon.SharpCore

/-! An antichain of source supports in dimension four independent of the
number of labels. Distinct slopes encode labels in a common ancillary plane. -/
noncomputable section
namespace QuantumCommon
open Matrix
variable {n : ℕ}

def compactCode (i : SharpLabels n) : ℂ := ((Fintype.equivFin _ i).val : ℂ)

theorem compact_code_inj : Function.Injective (@compactCode n) := by
  intro i j h
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  exact_mod_cast (show ((Fintype.equivFin _ i).val : ℂ) = (Fintype.equivFin _ j).val from h)

def compactSource (n : ℕ) (i : SharpLabels n) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | v 1 = (if i.1 then 1 else 0 : ℂ) * v 0 ∧ v 3 = compactCode i * v 2}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨h1,h2⟩ ⟨h3,h4⟩
    exact ⟨by simp [h1,h3,mul_add],by simp [h2,h4,mul_add]⟩
  smul_mem' := by
    rintro z v ⟨h1,h2⟩
    exact ⟨by simp [h1,mul_left_comm],by simp [h2,mul_left_comm]⟩

def compactTag (i : SharpLabels n) : Fin 4 → ℂ := ![0,0,1,compactCode i]

theorem compact_tag_mem (i : SharpLabels n) : compactTag i ∈ compactSource n i :=
  ⟨by simp [compactTag],by simp [compactTag]⟩

theorem compactSource_nonzero (i : SharpLabels n) : compactSource n i ≠ ⊥ := by
  intro h
  have ht := compact_tag_mem i
  rw [h,Submodule.mem_bot] at ht
  exact one_ne_zero (congrFun ht 2 : (1:ℂ) = 0)

theorem compactSource_le {i j : SharpLabels n}
    (h : compactSource n i ≤ compactSource n j) : i = j := by
  have ht := h (compact_tag_mem i)
  apply compact_code_inj
  simpa [compactTag] using ht.2

theorem compact_mixed {i j : SharpLabels n} (h : i.1 ≠ j.1)
    {v : Fin 4 → ℂ} (hi : v ∈ compactSource n i) (hj : v ∈ compactSource n j) :
    v = 0 := by
  have hne : compactCode i ≠ compactCode j :=
    fun e => h (congrArg Prod.fst (compact_code_inj e))
  have h2 : v 2 = 0 := by
    by_contra he
    exact hne (mul_right_cancel₀ he (hi.2.symm.trans hj.2))
  have h3 : v 3 = 0 := by rw [hi.2,h2,mul_zero]
  have h01 : v 1 = 0 ∧ v 0 = 0 := by
    have h1 := hi.1
    have h0 := hj.1
    cases e : i.1 <;> cases e' : j.1 <;> simp [e,e'] at h h1 h0 <;> grind
  funext a
  fin_cases a
  · exact h01.2
  · exact h01.1
  · exact h2
  · exact h3

theorem compact_side {S : Set (SharpLabels n)} {v : Fin 4 → ℂ}
    (h : ∀ i ∈ S, v ∈ compactSource n i) (hn : v ≠ 0) :
    ∃ b : Bool, S ⊆ SharpSide n b := by
  rcases Set.eq_empty_or_nonempty S with hs | ⟨i,hi⟩
  · exact ⟨false,hs ▸ Set.empty_subset _⟩
  refine ⟨i.1,?_⟩
  intro j hj
  exact Classical.byContradiction (fun hne => hn (compact_mixed hne (h j hj) (h i hi)))

def compactAxis (b : Bool) : Fin 4 → ℂ := ![1,if b then 1 else 0,0,0]

theorem compact_axis_mem {b : Bool} {i : SharpLabels n} (hi : i ∈ SharpSide n b) :
    compactAxis b ∈ compactSource n i := by
  change i.1 = b at hi
  exact ⟨by simp [compactAxis,hi],by simp [compactAxis]⟩

theorem compact_axis_pair (b c : Bool) :
    star (compactAxis b) ⬝ᵥ compactAxis c ≠ 0 := by
  cases b <;> cases c <;> norm_num [dotProduct,Fin.sum_univ_succ,compactAxis]

theorem compactSource_cross {S U : Set (SharpLabels n)} :
    SharpCross (compactSource n) S U ↔
    ∃ b c : Bool, S ⊆ SharpSide n b ∧ U ⊆ SharpSide n c := by
  constructor
  · rintro ⟨v,w,hv,hw,hn⟩
    obtain ⟨b,hb⟩ := compact_side hv (fun he => hn (by simp [he]))
    obtain ⟨c,hc⟩ := compact_side hw (fun he => hn (by simp [he]))
    exact ⟨b,c,hb,hc⟩
  · rintro ⟨b,c,hb,hc⟩
    exact ⟨_,_,fun i hi => compact_axis_mem (hb hi),fun i hi => compact_axis_mem (hc hi),
      compact_axis_pair b c⟩

end QuantumCommon
