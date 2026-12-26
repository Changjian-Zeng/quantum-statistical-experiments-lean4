import BandFrame

noncomputable section
namespace BandMass

open Finset InnerProductSpace ContinuousLinearMap SegmentProjection
open scoped InnerProductSpace ComplexOrder

variable {m p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : ℤ → E} {T : Finset ℤ} {W : ℤ → ℝ} {a : ℝ}

def target (T : Finset ℤ) (e : ℤ → E) (W : ℤ → ℝ) : E →L[ℂ] E :=
  ∑ x ∈ T, (W x:ℂ) • rankOne ℂ (e x) (e x)

def covers (m p : ℕ) (T : Finset ℤ) : Prop :=
  ∀ (i : Fin m) (x : ℤ), |x - (i.val:ℤ)| < (p:ℤ) → x ∈ T

theorem covers_interval (m p : ℕ) : covers m p (Ico (-(p:ℤ)) ((m:ℤ)+p)) := by
  intro i x b
  exact mem_Ico.mpr (window_range i ((mem_window i x).mpr b))

def localWeight (p : ℕ) (i : Fin m) (w : ℝ) (x : ℤ) :=
  if |x - (i.val:ℤ)| < (p:ℤ) then w else 0

def incoming (p : ℕ) (w : Fin m → ℝ) (x : ℤ) : ℝ :=
  ∑ i, localWeight p i (w i) x

theorem target_compare {f : ℤ → ℝ} (h : ∀ x ∈ T, f x ≤ a * W x) :
    target T e f ≤ (a:ℂ) • target T e W := by
  rw [target,target,smul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [smul_smul,← Complex.ofReal_mul]
  exact smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr (h x hx))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self _))

theorem incoming_card (p m : ℕ) (x : ℤ) :
    (univ.filter (fun i : Fin m => |x - (i.val:ℤ)| < (p:ℤ))).card ≤ min m (2*p-1) := by
  apply le_min
  · simpa using card_filter_le univ (fun i : Fin m => |x - (i.val:ℤ)| < (p:ℤ))
  have b : (univ.filter (fun i : Fin m => |x - (i.val:ℤ)| < (p:ℤ))).card ≤
      (Ioo (x-p) (x+p)).card := by
    refine card_le_card_of_injOn (fun i : Fin m => (i.val:ℤ)) ?_ ?_
    · intro i hi
      have h := abs_lt.mp (mem_filter.mp hi).2
      rw [mem_coe,mem_Ioo]
      change x - (p:ℤ) < (i.val:ℤ) ∧ (i.val:ℤ) < x + (p:ℤ)
      omega
    · intro i _ j _ eq
      dsimp at eq
      omega
  rw [Int.card_Ioo] at b
  omega

theorem incoming_bound {x : ℤ} {w : Fin m → ℝ} (i0 : ∀ i : Fin m, |x - (i.val:ℤ)| < (p:ℤ) → w i ≤ a * W x)
    (ha : 0 ≤ a) (hw : 0 ≤ W x) :
    incoming p w x ≤ ((min m (2*p-1):ℕ):ℝ) * a * W x := by
  unfold incoming localWeight
  rw [← sum_filter,mul_assoc]
  refine (sum_le_sum (fun i hi => i0 i (mem_filter.mp hi).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (incoming_card p m x)) (mul_nonneg ha hw)

variable [FiniteDimensional ℂ E]

theorem single_operator (he : Standard m p e) (ct : covers m p T)
    {i : Fin m} {w : ℝ} (hw : 0 ≤ w) {Y : E →L[ℂ] E}
    (hY : Y ≤ (bandSpace p e i).starProjection) :
    (w:ℂ) • Y ≤ target T e (localWeight p i w) := by
  refine (smul_le_smul_of_nonneg_left hY (Complex.zero_le_real.mpr hw)).trans ?_
  have f : T.filter (fun x => |x - (i.val:ℤ)| < (p:ℤ)) = window p i := by
    ext x
    rw [mem_filter,mem_window]
    exact ⟨And.right,fun h => ⟨ct i x h,h⟩⟩
  rw [band_projection he i,← f,smul_sum,sum_filter,target]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  by_cases h : |x - (i.val:ℤ)| < (p:ℤ) <;> simp [localWeight,h]

theorem position_bound (he : Standard m p e) (ct : covers m p T)
    {i : Fin m} {w : ℝ} (hw : 0 ≤ w) {Y : E →L[ℂ] E}
    (hY : Y ≤ (bandSpace p e i).starProjection) (ha : 0 ≤ a) (hW : ∀ x ∈ T, 0 ≤ W x)
    (b : ∀ x : ℤ, |x - (i.val:ℤ)| < (p:ℤ) → w ≤ a * W x) :
    (w:ℂ) • Y ≤ (a:ℂ) • target T e W := by
  refine (single_operator he ct hw hY).trans (target_compare (fun x hx => ?_))
  unfold localWeight
  split
  · exact b x ‹_›
  exact mul_nonneg ha (hW x hx)

theorem total_operator (he : Standard m p e) (ct : covers m p T)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {Y : Fin m → E →L[ℂ] E}
    (hY : ∀ i, Y i ≤ (bandSpace p e i).starProjection) :
    ∑ i, (w i:ℂ) • Y i ≤ target T e (incoming p w) := by
  refine (sum_le_sum fun i _ => single_operator he ct (hw i) (hY i)).trans ?_
  simp only [target,incoming,Complex.ofReal_sum,sum_smul]
  rw [sum_comm]

theorem positions_bound (he : Standard m p e) (ct : covers m p T)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {Y : Fin m → E →L[ℂ] E}
    (hY : ∀ i, Y i ≤ (bandSpace p e i).starProjection) (ha : 0 ≤ a) (hW : ∀ x ∈ T, 0 ≤ W x)
    (b : ∀ (i : Fin m) (x : ℤ), |x - (i.val:ℤ)| < (p:ℤ) → w i ≤ a * W x) :
    ∑ i, (w i:ℂ) • Y i ≤ (((((min m (2*p-1):ℕ):ℝ) * a):ℝ):ℂ) • target T e W := by
  refine (total_operator he ct hw hY).trans ?_
  exact target_compare fun x hx => incoming_bound (fun i => b i x) ha (hW x hx)

end BandMass
