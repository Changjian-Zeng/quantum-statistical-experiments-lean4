import QuantumCommon.GapPhase

/-! Bounds for weighted complex sums from a finite band of frequencies. -/
noncomputable section
namespace QuantumCommon

/-- Control of every weighted evaluation by its responses on the indicated
integer frequencies. An empty band is allowed. -/
def freqBand (u : ℝ) (l h : ℕ) (A : ℝ) (f : ℝ → ℂ) : Prop :=
  0 ≤ A ∧ ∀ {I : Type} [Fintype I] (x : I → ℝ) (w : I → ℂ) (M : ℝ), 0 ≤ M →
    (∀ r : ℕ, l ≤ r → r ≤ h → ‖∑ i, w i * gapPhase ((r : ℝ) * u * x i)‖ ≤ M) →
    ‖∑ i, w i * f (x i)‖ ≤ A * M

theorem phase_add (x y : ℝ) : gapPhase x * gapPhase y = gapPhase (x + y) := by
  rw [gapPhase, gapPhase, gapPhase, ← Complex.exp_add, Complex.ofReal_add, add_mul]

theorem band_zero (u : ℝ) (l h : ℕ) : freqBand u l h 0 (fun _ => 0) := by
  refine ⟨le_rfl, ?_⟩
  intro I _ x w M _ _
  simp

theorem band_const (u : ℝ) (c : ℂ) : freqBand u 0 0 ‖c‖ (fun _ => c) := by
  refine ⟨norm_nonneg _, ?_⟩
  intro I _ x w M _ hm
  have ht : ‖∑ i, w i‖ ≤ M := by simpa [gapPhase] using hm 0 le_rfl le_rfl
  rw [← Finset.sum_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem band_shift (u y : ℝ) : freqBand u 1 1 1 (fun x => gapPhase (u * (x - y))) := by
  refine ⟨zero_le_one, ?_⟩
  intro I _ x w M _ hm
  have ht : ‖∑ i, w i * gapPhase (u * x i)‖ ≤ M := by
    simpa only [Nat.cast_one, one_mul] using hm 1 le_rfl le_rfl
  have he (z : ℝ) : gapPhase (u * (z - y)) = gapPhase (u * z) * gapPhase (-(u * y)) := by
    rw [phase_add, mul_sub, sub_eq_add_neg]
  simp only [he, ← mul_assoc, ← Finset.sum_mul, norm_mul, phase_norm, mul_one, one_mul]
  exact ht

variable {u A B : ℝ} {l h l' h' : ℕ} {f g : ℝ → ℂ}

theorem freqBand.mono (hf : freqBand u l h A f)
    (hl : l' ≤ l) (hh : h ≤ h') (ha : A ≤ B) : freqBand u l' h' B f := by
  refine ⟨hf.1.trans ha, ?_⟩
  intro I _ x w M hM hm
  exact (hf.2 x w M hM (fun r a b => hm r (hl.trans a) (b.trans hh))).trans
    (mul_le_mul_of_nonneg_right ha hM)

theorem freqBand.add (hf : freqBand u l h A f) (hg : freqBand u l h B g) :
    freqBand u l h (A + B) (fun x => f x + g x) := by
  refine ⟨add_nonneg hf.1 hg.1, ?_⟩
  intro I _ x w M hM hm
  simp only [mul_add, Finset.sum_add_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 x w M hM hm) (hg.2 x w M hM hm))

theorem freqBand.sub (hf : freqBand u l h A f) (hg : freqBand u l h B g) :
    freqBand u l h (A + B) (fun x => f x - g x) := by
  refine ⟨add_nonneg hf.1 hg.1, ?_⟩
  intro I _ x w M hM hm
  simp only [mul_sub, Finset.sum_sub_distrib, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 x w M hM hm) (hg.2 x w M hM hm))

/-- Multiplying functions adds the two frequency intervals. -/
theorem freqBand.mul (hf : freqBand u l h A f) (hg : freqBand u l' h' B g) :
    freqBand u (l + l') (h + h') (A * B) (fun x => f x * g x) := by
  refine ⟨mul_nonneg hf.1 hg.1, ?_⟩
  intro I _ x w M hM hm
  simp only [← mul_assoc]
  have ht := hg.2 x (fun i => w i * f (x i)) (A * M) (mul_nonneg hf.1 hM)
  have hu : ‖∑ i, w i * f (x i) * g (x i)‖ ≤ B * (A * M) := by
    apply ht
    intro r hr hr'
    have he := hf.2 x (fun i => w i * gapPhase ((r : ℝ) * u * x i)) M hM
    rw [show (∑ i, w i * f (x i) * gapPhase ((r : ℝ) * u * x i)) =
      ∑ i, w i * gapPhase ((r : ℝ) * u * x i) * f (x i) from
        Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)]
    apply he
    intro t htl hth
    have hy := hm (t + r) (Nat.add_le_add htl hr) (Nat.add_le_add hth hr')
    simp only [mul_assoc _ (gapPhase _), phase_add]
    simpa only [Nat.cast_add, add_mul, add_comm] using hy
  rw [mul_left_comm B A, ← mul_assoc] at hu
  exact hu

theorem freqBand.pow (hf : freqBand u l h A f) (n : ℕ) :
    freqBand u (l * n) (h * n) (A ^ n) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using band_const u 1
  | succ n ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hf

theorem freqBand.sum {T : Type} (S : Finset T) {a : T → ℝ} {f : T → ℝ → ℂ}
    (hs : ∀ i ∈ S, freqBand u l h (a i) (f i)) :
    freqBand u l h (∑ i ∈ S, a i) (fun x => ∑ i ∈ S, f i x) := by
  refine ⟨Finset.sum_nonneg (fun i hi => (hs i hi).1), ?_⟩
  intro I _ x w M hM hm
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hs i hi).2 x w M hM hm)

end QuantumCommon
