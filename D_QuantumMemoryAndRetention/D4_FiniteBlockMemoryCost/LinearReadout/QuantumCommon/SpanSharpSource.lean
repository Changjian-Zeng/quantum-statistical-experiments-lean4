import QuantumCommon.SharpCore

/-! Two transverse but nonorthogonal source directions with label-specific coordinates. -/
namespace QuantumCommon
open Matrix
variable {n : ℕ}

def sharpSource (n : ℕ) (i : SharpLabels n) : Submodule ℂ (SharpInput n → ℂ) where
  carrier := {v | (∀ j, j ≠ i → v (.inr j) = 0) ∧
    v (.inl true) = (if i.1 then 1 else 0 : ℂ) * v (.inl false)}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv,ht⟩ ⟨hw,hu⟩
    exact ⟨fun j hj => by simp [hv j hj,hw j hj],by simp [ht,hu,mul_add]⟩
  smul_mem' := by
    rintro z v ⟨hv,ht⟩
    exact ⟨fun j hj => by simp [hv j hj],by simp [ht,mul_left_comm]⟩

theorem sharpSource_tag (i : SharpLabels n) :
    Pi.single (.inr i) 1 ∈ sharpSource n i := by
  refine ⟨?_,?_⟩
  · intro j hj
    simp [hj]
  · simp

theorem sharpSource_nonzero (i : SharpLabels n) : sharpSource n i ≠ ⊥ := by
  intro he
  have ht := sharpSource_tag i
  rw [he,Submodule.mem_bot] at ht
  simpa using congrFun ht (.inr i)

theorem sharpSource_le {i j : SharpLabels n} (h : sharpSource n i ≤ sharpSource n j) : i = j := by
  by_contra he
  have ht := h (sharpSource_tag i)
  simpa using ht.1 i he

theorem sharpSource_mixed {i j : SharpLabels n} (h : i.1 ≠ j.1)
    {v : SharpInput n → ℂ} (hi : v ∈ sharpSource n i) (hj : v ∈ sharpSource n j) :
    v = 0 := by
  have hp : i ≠ j := fun e => h (congrArg Prod.fst e)
  have hzero : v (.inl true) = 0 ∧ v (.inl false) = 0 := by
    have h1 := hi.2
    have h2 := hj.2
    cases e : i.1 <;> cases f : j.1 <;> simp [e,f] at h h1 h2 <;> grind
  ext a
  rcases a with (b | k)
  · cases b
    · exact hzero.2
    · exact hzero.1
  · by_cases he : k = i
    · exact hj.1 k (he ▸ hp)
    · exact hi.1 k he

theorem sharpSource_side {S : Set (SharpLabels n)} {v : SharpInput n → ℂ}
    (h : ∀ i ∈ S, v ∈ sharpSource n i) (hn : v ≠ 0) :
    ∃ b : Bool, S ⊆ SharpSide n b := by
  rcases Set.eq_empty_or_nonempty S with hs | ⟨i,hi⟩
  · exact ⟨false,hs ▸ Set.empty_subset _⟩
  refine ⟨i.1,?_⟩
  intro j hj
  exact Classical.byContradiction (fun hne => hn (sharpSource_mixed hne (h j hj) (h i hi)))

def sharpDirection (n : ℕ) (b : Bool) : SharpInput n → ℂ
  | .inl false => 1
  | .inl true => if b then 1 else 0
  | .inr _ => 0

theorem sharpDirection_mem {b : Bool} {i : SharpLabels n} (hi : i ∈ SharpSide n b) :
    sharpDirection n b ∈ sharpSource n i := by
  change i.1 = b at hi
  exact ⟨fun _ _ => rfl,by simp [sharpDirection,hi]⟩

theorem sharpDirection_pair (n : ℕ) (b c : Bool) :
    star (sharpDirection n b) ⬝ᵥ sharpDirection n c ≠ 0 := by
  cases b <;> cases c <;>
    norm_num [dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,sharpDirection]

theorem sharpSource_cross {S U : Set (SharpLabels n)} :
    SharpCross (sharpSource n) S U ↔
    ∃ b c : Bool, S ⊆ SharpSide n b ∧ U ⊆ SharpSide n c := by
  constructor
  · rintro ⟨v,w,hv,hw,hn⟩
    obtain ⟨b,hb⟩ := sharpSource_side hv (fun he => hn (by simp [he]))
    obtain ⟨c,hc⟩ := sharpSource_side hw (fun he => hn (by simp [he]))
    exact ⟨b,c,hb,hc⟩
  · rintro ⟨b,c,hb,hc⟩
    exact ⟨_,_,fun i hi => sharpDirection_mem (hb hi),fun i hi => sharpDirection_mem (hc hi),
      sharpDirection_pair n b c⟩

end QuantumCommon

