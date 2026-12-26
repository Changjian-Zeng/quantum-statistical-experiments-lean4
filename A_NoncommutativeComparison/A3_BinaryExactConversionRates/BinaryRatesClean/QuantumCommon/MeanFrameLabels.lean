import QuantumCommon.MeanFramePure

/-! Matching simple likelihood ratios by the nonzero traces of
their spectral slices, including a zero second weight. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {a b : I → ℝ} {c d : J → ℝ}

theorem frameSlice_single (hv : IsUnit V) (_ha : ∀ i, 0 < a i)
    (hu : Function.Injective (fun i => b i/a i)) (i : I) :
    pairField V (frameSlice a b 1 (b i/a i)) =
      ((a i * colMass V i : ℝ) : ℂ) • framePure V i := by
  rw [framePure_decompose hv,frameSlice_weight,Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have he : b i/a i ≠ b k/a k := fun h => hk (hu h.symm)
    simp [he]
  · simp

theorem frameSlice_present (hv : IsUnit V) (ha : ∀ i, 0 < a i)
    (hu : Function.Injective (fun i => b i/a i)) (t : ℝ) :
    (pairField V (frameSlice a b 1 t)).trace ≠ 0 ↔ ∃ i, b i/a i = t := by
  constructor
  · intro h
    by_contra! he
    have hz : frameSlice a b 1 t = fun _ => 0 := by
      rw [frameSlice_weight]
      funext i
      simp [Ne.symm (he i)]
    rw [hz] at h
    simp [pairField] at h
  · rintro ⟨i,rfl⟩
    rw [frameSlice_single hv ha hu,trace_smul,(framePure_state hv i).2,smul_eq_mul,mul_one]
    exact_mod_cast (mul_pos (ha i) (colMass_pos hv i)).ne'

theorem frame_equiv {T : PositiveTP I J} (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j)
    (hu : Function.Injective (fun i => b i/a i)) (hz : Function.Injective (fun j => d j/c j))
    (h : frameSectors T.act V W a b c d) :
    ∃ e : I ≃ J, ∀ i, d (e i)/c (e i) = b i/a i := by
  have he (t : ℝ) (ht : 0 ≤ t) : (∃ i, b i/a i = t) ↔ (∃ j, d j/c j = t) := by
    rw [← frameSlice_present hv ha hu,← frameSlice_present hw hc hz,
      ← (h 1 t zero_le_one ht).1,T.trace_eq]
  have ex (i : I) : ∃ j, d j/c j = b i/a i :=
    (he _ (div_nonneg (hb i) (ha i).le)).mp ⟨i,rfl⟩
  choose f hf using ex
  have hfi : Function.Injective f := by
    intro i k e
    apply hu
    dsimp
    rw [← hf i,← hf k,e]
  have hfs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := (he _ (div_nonneg (hd j) (hc j).le)).mpr ⟨j,rfl⟩
    exact ⟨i,hz ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,hf⟩

theorem frame_simple_atoms (T : PositiveTP I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 ≤ d j)
    (hu : Function.Injective (fun i => b i/a i)) (hz : Function.Injective (fun j => d j/c j))
    (h : frameSectors T.act V W a b c d) :
    ∃ e : I ≃ J, ∀ i, a i * colMass V i = c (e i) * colMass W (e i) ∧
      b i * colMass V i = d (e i) * colMass W (e i) ∧
      T.act (framePure V i) = framePure W (e i) := by
  obtain ⟨e,he⟩ := frame_equiv hv hw ha hb hc hd hu hz h
  refine ⟨e,?_⟩
  intro i
  have hj := he i
  have hX := (h 1 (b i/a i) zero_le_one (div_nonneg (hb i) (ha i).le)).1
  rw [frameSlice_single hv ha hu i,← hj,frameSlice_single hw hc hz (e i),map_smul] at hX
  have ht := congrArg Matrix.trace hX
  rw [trace_smul,T.trace_eq,trace_smul,(framePure_state hv i).2,(framePure_state hw (e i)).2,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ht
  have he₁ := Complex.ofReal_injective ht
  refine ⟨he₁,?_,?_⟩
  · calc
      b i * colMass V i = (b i / a i) * (a i * colMass V i) := by
        rw [← mul_assoc,div_mul_cancel₀ _ (ha i).ne']
      _ = (d (e i) / c (e i)) * (c (e i) * colMass W (e i)) := by rw [he₁,hj]
      _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ (hc (e i)).ne']
  · rw [← he₁] at hX
    have hne : ((a i * colMass V i : ℝ):ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (ha i) (colMass_pos hv i)).ne'
    exact (smul_right_injective _ hne) hX

end QuantumCommon
