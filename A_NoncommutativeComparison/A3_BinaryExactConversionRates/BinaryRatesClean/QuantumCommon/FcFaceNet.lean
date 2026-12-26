import QuantumCommon.FcFaceNear

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real Finset
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {ρ : ℚ} {n : ℕ}

/-- Symmetric interior geometric samples. The last pair also serves
    as the central samples. -/
def fcFaceNet (ρ : ℚ) (n : ℕ) : Finset ℚ :=
  ((range (n+1)).image (fun j => ρ^(j+1))) ∪
  ((range (n+1)).image (fun j => -(ρ^(j+1))))

theorem fcFaceNet_card (ρ : ℚ) (n : ℕ) :
    (fcFaceNet ρ n).card ≤ 2*(n+1) := by
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans_eq (card_range _))
    (card_image_le.trans_eq (card_range _))

theorem fcFaceNet_nonempty (ρ : ℚ) (n : ℕ) : (fcFaceNet ρ n).Nonempty :=
  ⟨_,mem_union.mpr (Or.inl (mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_self n),rfl⟩))⟩

theorem fcFaceNet_good (hp : 0 < (ρ:ℝ)) (hu : (ρ:ℝ) < 1) (n : ℕ) :
    ∀ q ∈ fcFaceNet ρ n, WinLabel q := by
  have h (j : ℕ) : 0 < (ρ:ℝ)^(j+1) ∧ (ρ:ℝ)^(j+1) < 1 :=
    ⟨pow_pos hp _, pow_lt_one₀ hp.le hu (Nat.succ_ne_zero _)⟩
  intro q hq
  rcases mem_union.mp hq with hh | hh
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    unfold WinLabel
    push_cast
    exact ⟨by linarith [h j],(h j).2,(h j).1.ne'⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    unfold WinLabel
    push_cast
    exact ⟨by linarith [h j],by linarith [h j],(neg_lt_zero.mpr (h j).1).ne⟩

theorem fcFaceNet_index {x y : ℝ} (hy : y ≤ 1) (hl : x^(n+1) ≤ y) :
    ∃ j ≤ n, x^(j+1) ≤ y ∧ y ≤ x^j := by
  induction n with
  | zero => exact ⟨0,le_rfl,hl,by simpa using hy⟩
  | succ n ih =>
    rcases le_total y (x^(n+1)) with he | he
    · exact ⟨n+1,le_rfl,hl,he⟩
    obtain ⟨j,hj,hj'⟩ := ih he
    exact ⟨j,Nat.le_succ_of_le hj,hj'⟩

theorem fcFaceNet_cover (hp : 0 < (ρ:ℝ)) (n : ℕ) (s : AltInterval) :
    ∃ q ∈ fcFaceNet ρ n,
      (∃ w : ℝ, (ρ:ℝ) ≤ w ∧ w ≤ 1 ∧ (q:ℝ) = w*s.val) ∨
      ((0 ≤ s.val ∧ 0 ≤ (q:ℝ) ∨ s.val ≤ 0 ∧ (q:ℝ) ≤ 0) ∧
        |s.val - (q:ℝ)| ≤ (ρ:ℝ)^(n+1)) := by
  have pos (j : ℕ) (hj : j ≤ n) : ρ^(j+1) ∈ fcFaceNet ρ n :=
    mem_union.mpr (Or.inl (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))
  have neg (j : ℕ) (hj : j ≤ n) : -(ρ^(j+1)) ∈ fcFaceNet ρ n :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))
  have hu := abs_le.mpr s.property
  rcases le_total |s.val| ((ρ:ℝ)^(n+1)) with hl | hl
  · rcases le_total 0 s.val with h | h
    · refine ⟨_,pos n le_rfl,Or.inr ?_⟩
      push_cast
      rw [abs_of_nonneg h] at hl
      exact ⟨Or.inl ⟨h,pow_nonneg hp.le _⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · refine ⟨_,neg n le_rfl,Or.inr ?_⟩
      push_cast
      rw [abs_of_nonpos h] at hl
      exact ⟨Or.inr ⟨h,neg_nonpos.mpr (pow_nonneg hp.le _)⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨j,hj,ha,hb⟩ := fcFaceNet_index hu hl
  have hs := (pow_pos hp (j+1)).trans_le ha
  let w := (ρ:ℝ)^(j+1) / |s.val|
  have hw : (ρ:ℝ) ≤ w := (le_div_iff₀ hs).mpr (by
    rw [pow_succ,mul_comm _ (ρ:ℝ)]
    exact mul_le_mul_of_nonneg_left hb hp.le)
  have hw' : w ≤ 1 := (div_le_one hs).mpr ha
  have he : w * |s.val| = (ρ:ℝ)^(j+1) := div_mul_cancel₀ _ hs.ne'
  rcases le_total 0 s.val with h | h
  · refine ⟨_,pos j hj,Or.inl ⟨w,hw,hw',?_⟩⟩
    push_cast
    rwa [abs_of_nonneg h,eq_comm] at he
  · refine ⟨_,neg j hj,Or.inl ⟨w,hw,hw',?_⟩⟩
    push_cast
    rw [abs_of_nonpos h,mul_neg] at he
    rw [← he, neg_neg]

/-- A closed formula for the depth required to reach 1/N. -/
def fcFaceDepth (ρ : ℚ) (N : ℕ) : ℕ := ⌈log N / (1 - (ρ:ℝ))⌉₊

theorem fcFaceDepth_le (hp : 0 < (ρ:ℝ)) (hu : (ρ:ℝ) < 1) {N : ℕ} (hn : 0 < (N:ℝ)) :
    (ρ:ℝ)^(fcFaceDepth ρ N+1) ≤ (N:ℝ)⁻¹ := by
  have h : log N / (1 - (ρ:ℝ)) ≤ (fcFaceDepth ρ N : ℝ) := Nat.le_ceil _
  have ht := (div_le_iff₀ (sub_pos.mpr hu)).mp h
  rw [← Real.log_le_log_iff (pow_pos hp _) (inv_pos.mpr hn),log_pow,log_inv]
  push_cast
  linarith only [ht,hu,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
    (show (0:ℝ) ≤ (fcFaceDepth ρ N : ℝ) + 1 by positivity)]

end QuantumCommon
