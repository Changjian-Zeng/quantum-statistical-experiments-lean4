import NobDegWord

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

omit [Fintype D] in
theorem slotEmbed_sum {I : Type} (s : Finset (Fin m)) (A : I → Sq (s → D)) (t : Finset I) :
    slotEmbed s (∑ i ∈ t, A i) = ∑ i ∈ t, slotEmbed s (A i) := by
  ext x y
  simp only [slotEmbed,Matrix.of_apply,Matrix.sum_apply]
  split <;> simp [*]

theorem word_zero_high [Nonempty D] (U : D × D → Sq D) (o : D × D) (ho : U o = 1)
    (hU : ∀ t r, ((U t)ᴴ * U r).trace = if t = r then (Fintype.card D:ℂ) else 0)
    {g : ℕ} {A : Sq (Fin m → D)} (ha : A ∈ degreeSpace D m g)
    (w : Fin m → D × D) (hw : g < (activeSlots o w).card) :
    ((wordSystem U w)ᴴ * A).trace = 0 := by
  unfold degreeSpace at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,B,rfl⟩ := hx
    obtain ⟨c,hc⟩ := word_span U hU B
    rw [← hc,slotEmbed_sum,Matrix.mul_sum,Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro y _
    obtain ⟨z,hz,e⟩ := word_local U o ho s y
    have hne : w ≠ z := fun he => hw.not_ge ((Finset.card_le_card (he.symm ▸ hz)).trans hs)
    rw [slotEmbed_smul,e,Matrix.mul_smul,Matrix.trace_smul,word_trace U hU,ite_eq_right hne,
      smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add,Matrix.trace_add,hx,hy,add_zero]
  | smul a x _ h => rw [Matrix.mul_smul,Matrix.trace_smul,h,smul_zero]

theorem sum_active {X : Type} [AddCommMonoid X]
    (o : D × D) (g : ℕ) (f : (Fin m → D × D) → X)
    (hf : ∀ w, g < (activeSlots o w).card → f w = 0) :
    ∑ s : SlotSets m g, (∑ w with activeSlots o w = s.val, f w) = ∑ w, f w := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : (activeSlots o w).card ≤ g
  · let t : SlotSets m g := ⟨activeSlots o w,h⟩
    rw [Finset.sum_eq_single t]
    · simp [t]
    · intro s _ hs
      exact ite_eq_right (fun he => hs (Subtype.ext he.symm))
    simp
  simp [hf w (lt_of_not_ge h)]

end NonorthogonalBalancing
