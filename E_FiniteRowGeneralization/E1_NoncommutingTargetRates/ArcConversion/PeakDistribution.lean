import PeakMoment
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open CircleRead TargetForms PeakForms CircleLimits
variable {L : Type} [Fintype L] {c : L → ℝ} {b : L} {X Y : Packet L}

def weightedMix {A : Type} (t : ℝ) (u v : A → ℝ) := fun i => (1-t)*u i + t*v i

theorem weighted_sum {A : Type} [Fintype A] (t : ℝ) (u v : A → ℝ) :
    ∑ i, weightedMix t u v i = (1-t)*(∑ i, u i) + t*(∑ i, v i) := by
  simp only [weightedMix,Finset.sum_add_distrib,Finset.mul_sum]

theorem weighted_pos {A : Type} {u v : A → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (a : ∀ i, 0 ≤ u i) (d : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ weightedMix t u v i := fun i =>
  add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (a i)) (mul_nonneg ht (d i))

theorem matching_mix {u v : L → ℝ} {w z : L × L → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (a : Matching u w) (d : Matching v z) :
    Matching (weightedMix t u v) (weightedMix t w z) := by
  refine ⟨weighted_pos ht hu a.1 d.1,by rw [weighted_sum,a.2.1,d.2.1];ring,fun i => ?_⟩
  simp only [weightedMix,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination (1-t)*a.2.2 i + t*d.2.2 i

theorem diagonal_match {u : L → ℝ} (hn : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) :
    ∃ w, Matching u w := by
  classical
  refine ⟨fun i => if i.1=i.2 then u i.1 else 0,fun i => ite_nonneg (hn _) le_rfl,?_,?_⟩
  · rw [Fintype.sum_prod_type];simp [hs]
  intro i
  simp [two_mul]

theorem regular_match (b : L) [Nontrivial L] {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) :
    ∃ (v : L → ℝ) (z : Pairs L → ℝ), (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      0 < v b ∧ v b < 1 ∧ Matching (enlarged θ v) z := by
  let v := fun _ : L => (Fintype.card L : ℝ)⁻¹
  have d : (1:ℝ) < (Fintype.card L : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial L))
  have e : 0 < (Fintype.card L : ℝ) := one_pos.trans d
  have vs : ∑ i, v i = 1 := by simp [v]
  have n : ∀ i, 0 ≤ enlarged θ v i := by
    rintro (_|i)
    · exact sub_nonneg.mpr hu
    simp only [enlarged,degreePart,vs,div_one]
    exact mul_nonneg ht.le (inv_pos.mpr e).le
  have g : ∑ i, enlarged θ v i = 1 := by
    rw [Fintype.sum_option]
    simp only [enlarged,degreePart,vs,div_one,← Finset.mul_sum];ring
  obtain ⟨z,hz⟩ := diagonal_match n g
  exact ⟨v,z,fun _ => (inv_pos.mpr e).le,vs,inv_pos.mpr e,inv_lt_one_of_one_lt₀ d,hz⟩

theorem rescaled_match {v : L → ℝ} {θ : ℝ} {w z : Pairs L → ℝ} {t : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    (hv : ∀ i, 0 ≤ v i) (hd : ∑ i, v i = 1) (hb : 0 < v b) (he : v b < 1)
    (a : Matching (enlarged θ c) w) (d : Matching (enlarged θ v) z)
    (ht : 0 < t) (hu : t ≤ 1) :
    ∃ u : L → ℝ, (∀ i, 0 ≤ u i) ∧ 1 < ∑ i, u i ∧ u b = 1 ∧
      Matching (enlarged θ u) (weightedMix t w z) := by
  let r := weightedMix t c v
  have h : ∑ i, r i = 1 := by rw [weighted_sum,hs,hd];ring
  have k : c b ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ b)
  have pos : 0 < r b := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (hc b))
    (mul_pos ht hb)
  have lt : r b < 1 := by
    unfold r weightedMix
    nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hu)]
  let u := fun i => r i / r b
  have h' : ∑ i, u i = 1 / r b := by unfold u;rw [← Finset.sum_div,h]
  refine ⟨u,fun i => div_nonneg (weighted_pos ht.le hu hc hv i) pos.le,
    h'.symm ▸ ((one_lt_div pos).mpr lt),div_self pos.ne',?_⟩
  have eq : enlarged θ u = weightedMix t (enlarged θ c) (enlarged θ v) := by
    funext i
    cases i with
    | none => simp only [enlarged,weightedMix];ring
    | some i =>
      simp only [weightedMix,enlarged,degreePart,h',hs,hd,div_one]
      rw [show u i / (1 / r b) = r i by unfold u;field_simp]
      unfold r weightedMix
      ring
  rw [eq]
  exact matching_mix ht.le hu a d

end OrderFamily
