import QuantumCommon.CalibCompact

/-! A qutrit source. At a nonzero common vector, all labels have either
the same color or at most one representative per color. -/
noncomputable section
namespace QuantumCommon
open Matrix Module
variable {n : ℕ}

def tritOffset (b : Bool) : ℂ := if b then 1 else 0

def tritSource (n : ℕ) (i : SharpLabels n) : Submodule ℂ (Fin 3 → ℂ) where
  carrier := {v | v 1 = tritOffset i.1 * v 0 + compactCode i * v 2}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change v 1 = _ at hv
    change w 1 = _ at hw
    change v 1 + w 1 = tritOffset i.1 * (v 0 + w 0) + compactCode i * (v 2 + w 2)
    rw [hv,hw]
    ring
  smul_mem' := by
    intro a v hv
    change v 1 = _ at hv
    change a * v 1 = tritOffset i.1 * (a * v 0) + compactCode i * (a * v 2)
    rw [hv]
    ring

def tritTag (i : SharpLabels n) : Fin 3 → ℂ := ![0,compactCode i,1]

theorem trit_tag_mem (i : SharpLabels n) : tritTag i ∈ tritSource n i := by
  change compactCode i = tritOffset i.1 * 0 + compactCode i * 1
  simp

theorem tritSource_nonzero (i : SharpLabels n) : tritSource n i ≠ ⊥ := by
  intro he
  have h := trit_tag_mem i
  rw [he,Submodule.mem_bot] at h
  exact one_ne_zero (congrFun h 2 : (1:ℂ) = 0)

theorem tritSource_le {i j : SharpLabels n}
    (h : tritSource n i ≤ tritSource n j) : i = j := by
  have he := h (trit_tag_mem i)
  change compactCode i = tritOffset j.1 * 0 + compactCode j * 1 at he
  exact compact_code_inj (by simpa using he)

theorem tritSource_finrank (i : SharpLabels n) :
    finrank ℂ (tritSource n i) = 2 := by
  let f : tritSource n i →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![v.val 0,v.val 2]
      map_add' := by intro v w; funext k; fin_cases k <;> rfl
      map_smul' := by intro c v; funext k; fin_cases k <;> rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w he
      have h0 : v.val 0 = w.val 0 := congrFun he 0
      have h2 : v.val 2 = w.val 2 := congrFun he 1
      apply Subtype.ext
      funext k
      fin_cases k
      · exact h0
      · have hv : v.val 1 = tritOffset i.1 * v.val 0 + compactCode i * v.val 2 := v.property
        have hw : w.val 1 = tritOffset i.1 * w.val 0 + compactCode i * w.val 2 := w.property
        rw [h0,h2] at hv
        exact hv.trans hw.symm
      · exact h2
    · intro x
      let v : Fin 3 → ℂ := ![x 0,tritOffset i.1 * x 0 + compactCode i * x 1,x 1]
      refine ⟨⟨v,rfl⟩,?_⟩
      funext k
      fin_cases k <;> rfl
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

theorem tritSource_finrank_le_two (i : SharpLabels n) :
    finrank ℂ (tritSource n i) ≤ 2 := (tritSource_finrank i).le

theorem tritSource_bad (_hn : 0 < n) :
    SharpCross (tritSource n) (SharpSide n false) (SharpSide n true) := by
  refine ⟨![1,0,0],![1,1,0],?_,?_,?_⟩
  · intro i h
    change i.1 = false at h
    change 0 = tritOffset i.1 * 1 + compactCode i * 0
    simp [tritOffset,h]
  · intro i h
    change i.1 = true at h
    change 1 = tritOffset i.1 * 1 + compactCode i * 0
    simp [tritOffset,h]
  · simp [dotProduct,Fin.sum_univ_succ]

theorem trit_source_cases {S : Set (SharpLabels n)} {v : Fin 3 → ℂ}
    (hv : ∀ i ∈ S, v ∈ tritSource n i) (hne : v ≠ 0) :
    (∃ b, S ⊆ SharpSide n b) ∨
    ∃ g : Bool → Option (Fin n), ∀ i ∈ S, i.2 = g i.1 := by
  have eq (i : SharpLabels n) (hi : i ∈ S) :
      v 1 = tritOffset i.1 * v 0 + compactCode i * v 2 := hv i hi
  by_cases ht : v 2 = 0
  · left
    rcases Set.eq_empty_or_nonempty S with h | ⟨i,hi⟩
    · exact ⟨false,h ▸ Set.empty_subset _⟩
    refine ⟨i.1,fun j hj => ?_⟩
    change j.1 = i.1
    have ha := eq i hi
    have hb := eq j hj
    by_contra hji
    have hz : v 1 = 0 ∧ v 0 = 0 := by
      cases a : i.1 <;> cases b : j.1 <;>
        simp [tritOffset,a,b,ht] at ha hb hji <;> grind
    apply hne
    funext k
    fin_cases k
    · exact hz.2
    · exact hz.1
    · exact ht
  · right
    have unique (i j : SharpLabels n) (hi : i ∈ S) (hj : j ∈ S)
        (hij : i.1 = j.1) : i = j := by
      have e := (eq i hi).symm.trans (eq j hj)
      rw [hij] at e
      exact compact_code_inj (mul_right_cancel₀ ht (add_left_cancel e))
    have pick (b : Bool) : ∃ j : Option (Fin n), ∀ i ∈ S, i.1 = b → i.2 = j := by
      by_cases h : ∃ i ∈ S, i.1 = b
      · obtain ⟨i,hi,he⟩ := h
        exact ⟨i.2,fun j hj hjb => congrArg Prod.snd (unique j i hj hi (hjb.trans he.symm))⟩
      · exact ⟨none,fun i hi he => (h ⟨i,hi,he⟩).elim⟩
    choose g hg using pick
    exact ⟨g,fun i hi => hg _ i hi rfl⟩

end QuantumCommon
