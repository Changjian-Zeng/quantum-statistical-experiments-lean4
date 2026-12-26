import QuantumCommon.SharpCore

/-! A sharp obstruction requiring two sets of d-1 labels in dimension d. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder

def sharpSlope (n : ℕ) (b : Bool) : ℂ :=
  if b then -1 / ((n : ℂ) + 1) else 1

def sharpTarget (n : ℕ) (i : SharpLabels n) : Submodule ℂ (SharpOutput n → ℂ) where
  carrier := {v | v (some i.2) = sharpSlope n i.1 * v none}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change v (some i.2) = _ at hv
    change w (some i.2) = _ at hw
    change v (some i.2) + w (some i.2) = sharpSlope n i.1 * (v none + w none)
    rw [hv,hw,mul_add]
  smul_mem' := by
    intro a v hv
    change v (some i.2) = sharpSlope n i.1 * v none at hv
    change a * v (some i.2) = sharpSlope n i.1 * (a * v none)
    rw [hv,mul_left_comm]

def sharpAxis (n : ℕ) (b : Bool) : SharpOutput n → ℂ
  | none => 1
  | some _ => sharpSlope n b

theorem sharp_slope_ne (n : ℕ) (b : Bool) : sharpSlope n b ≠ 0 := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  cases b <;> simp [sharpSlope,hn]

theorem sharp_axis_mem (n : ℕ) (b : Bool) (i : SharpLabels n)
    (h : i ∈ SharpSide n b) : sharpAxis n b ∈ sharpTarget n i := by
  change sharpSlope n b = sharpSlope n i.1 * 1
  rw [show i.1 = b from h,mul_one]

theorem sharp_axis_ne (n : ℕ) (b : Bool) : sharpAxis n b ≠ 0 := by
  intro h
  have he := congrFun h none
  exact one_ne_zero he

theorem sharp_target_nonzero (n : ℕ) (i : SharpLabels n) : sharpTarget n i ≠ ⊥ := by
  intro h
  have he := sharp_axis_mem n i.1 i rfl
  rw [h] at he
  exact sharp_axis_ne n i.1 he

theorem sharp_cross_swap {τ ι : Type} [Fintype ι]
    {T : τ → Submodule ℂ (ι → ℂ)} {S U : Set τ} (h : SharpCross T S U) :
    SharpCross T U S := by
  obtain ⟨v,w,hv,hw,hn⟩ := h
  refine ⟨w,v,hw,hv,fun he => hn ?_⟩
  rw [star_dotProduct,he,star_zero]

theorem sharp_full_orthogonal (n : ℕ) :
    ¬ SharpCross (sharpTarget n) (SharpSide n false) (SharpSide n true) := by
  rintro ⟨v,w,hv,hw,hn⟩
  have h1 (j : Option (Fin n)) : v (some j) = v none := by
    have h : v (some j) = sharpSlope n false * v none := hv (false,j) rfl
    simpa [sharpSlope] using h
  have h2 (j : Option (Fin n)) : w (some j) = (-1 / ((n : ℂ) + 1)) * w none :=
    hw (true,j) rfl
  apply hn
  rw [dotProduct,Fintype.sum_option]
  simp only [Pi.star_apply,h1,h2,Finset.sum_const,Finset.card_univ,Fintype.card_option,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

/-- Missing a label makes its coordinate available as a common vector. -/
theorem sharp_proper_cross {n : ℕ} {S U : Set (SharpLabels n)} {b c : Bool}
    (hs : S ⊆ SharpSide n b) (hu : U ⊆ SharpSide n c)
    (he : S ≠ SharpSide n b) : SharpCross (sharpTarget n) U S := by
  obtain ⟨⟨a,j⟩,ha,hj⟩ := Set.exists_of_ssubset (show S ⊂ SharpSide n b from
    ⟨hs,fun h => he (Set.Subset.antisymm hs h)⟩)
  change a = b at ha
  subst a
  refine ⟨sharpAxis n c,Pi.single (some j) 1,fun i hi => sharp_axis_mem n c i (hu hi),?_,?_⟩
  · intro i hi
    have hc : i.1 = b := hs hi
    have hn : i.2 ≠ j := by
      intro h
      exact hj ((Prod.ext hc h : i = (b,j)) ▸ hi)
    change (Pi.single (some j) (1:ℂ) : SharpOutput n → ℂ) (some i.2) =
      sharpSlope n i.1 * (Pi.single (some j) (1:ℂ) : SharpOutput n → ℂ) none
    simp [hn]
  · rw [dotProduct_single_one,Pi.star_apply]
    exact star_ne_zero.mpr (sharp_slope_ne n c)

theorem sharp_target_cross_iff {n : ℕ} {S U : Set (SharpLabels n)}
    (hm : ∃ b c : Bool, S ⊆ SharpSide n b ∧ U ⊆ SharpSide n c) :
    SharpCross (sharpTarget n) S U ↔
      ¬ ((S = SharpSide n false ∧ U = SharpSide n true) ∨
        (S = SharpSide n true ∧ U = SharpSide n false)) := by
  constructor
  · rintro h (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact sharp_full_orthogonal n h
    · exact sharp_full_orthogonal n (sharp_cross_swap h)
  · intro he
    obtain ⟨b,c,hs,hu⟩ := hm
    by_cases h1 : S = SharpSide n b
    · by_cases h2 : U = SharpSide n c
      · have hbc : b = c := by
          cases b <;> cases c
          · rfl
          · exact (he (Or.inl ⟨h1,h2⟩)).elim
          · exact (he (Or.inr ⟨h1,h2⟩)).elim
          · rfl
        subst c
        exact ⟨sharpAxis n b,sharpAxis n b,fun i hi => sharp_axis_mem n b i (hs hi),
          fun i hi => sharp_axis_mem n b i (hu hi),
          fun h => sharp_axis_ne n b (dotProduct_star_self_eq_zero.mp h)⟩
      · exact sharp_proper_cross hu hs h2
    · exact sharp_cross_swap (sharp_proper_cross hs hu h1)

end QuantumCommon
