import GaussianCompact
import GaussianDual
import GaussianPhysical

noncomputable section
namespace GaussianRange
open Real Set Filter Topology MeasureTheory AuxiliaryRadius LatticeReturn SymmetricReturn
set_option maxHeartbeats 1800000

variable {u v A R B b : ℝ}

theorem threshold (hu : 0 < u) (hv : u < v) (hB : 0 < B) :
    IsLeast {A : ℝ | 0 ≤ A ∧ Admits u v A (exp B)} (optimum u v B) :=
  ⟨⟨optimum_nonneg hu hv hB,realized hu hv hB⟩,fun _ g => optimal hu hv g.1 g.2⟩

theorem positive (hu : 0 < u) (hv : u < v) (hB : 0 < B) (lt : B < log (√(v/u))) :
    0 < optimum u v B := by
  refine lt_of_le_of_ne (optimum_nonneg hu hv hB) ?_
  intro e
  have l := exp_le_exp.mp (center_lower hu hv (realized hu hv hB))
  have vp := hu.trans hv
  rw [← e,exponent] at l
  rw [log_sqrt (by positivity),log_div vp.ne' hu.ne'] at lt
  linarith

theorem compact_neg {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {z : X} (f : X → Y → ℝ) (h : Continuous (Function.uncurry f)) (hz : ∀ y, f z y < 0) :
    ∀ᶠ x in 𝓝 z, ∀ y, f x y < 0 := by
  let F : C(X × Y,ℝ) := ⟨_,h⟩
  have h₁ := (ContinuousMap.isOpen_setOfPred_mapsTo (X:=Y) isCompact_univ
    (isOpen_Iio (a:=(0:ℝ))))
  have ev := F.curry.continuous.continuousAt (x:=z)
    (h₁.mem_nhds (show F.curry z ∈ _ from fun y _ => hz y))
  exact Filter.mem_of_superset ev fun x hx y => hx (mem_univ y)

theorem radius_strict (hu : 0 < u) (hv : u < v) (ha : 0 < A) (h : A ∈ feasible u v B) :
    optimum u v B < A := by
  classical
  obtain ⟨_,m,P,hp,hb,cmp⟩ := h
  obtain ⟨T,ht,he⟩ := ends hu hv B
  have ratio (x : ℝ) : ∑ i, P.p i * kernel u v B (x-P.y i) < 0 := by
    simp only [kernel,profile,Finset.sum_sub_distrib,mul_sub,mul_left_comm (P.p _) (exp B)]
    rw [← Finset.mul_sum,sub_neg]
    exact cmp x
  let f : ℝ → Band (A+T) → ℝ := fun c x =>
    ∑ i, P.p i * kernel u v B ((x:ℝ)-c*P.y i)
  have near := compact_neg (z:=1) f (by unfold Function.uncurry f kernel profile;fun_prop)
    (fun x => by simpa [f] using ratio (x:ℝ))
  obtain ⟨c,hc,hc',ok⟩ := ((show ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 from self_mem_nhdsWithin).and
    (((lt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ c : ℝ in 𝓝 1, 0 < c).and
      near).filter_mono nhdsWithin_le_nhds)).exists
  let y := fun i => c * P.y i
  have hy (i) : |y i| ≤ c*A := by
    rw [show y i = c * P.y i from rfl,abs_mul,abs_of_pos hc']
    exact mul_le_mul_of_nonneg_left (hb i) hc'.le
  have lt : c*A < A := mul_lt_of_lt_one_left ha hc
  have test (x : ℝ) : ∑ i, P.p i * difference u v B (x-y i) < 0 := by
    by_cases hx : |x| ≤ A+T
    · exact ok ⟨x,abs_le.mp hx⟩
    have : NeZero m := ⟨P.size.ne'⟩
    refine Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hp i) (he _ ?_))
      Finset.univ_nonempty
    have t := abs_add_le (x-y i) (y i)
    rw [sub_add_cancel] at t
    linarith [hy i]
  obtain ⟨Q,hq,hy',hw⟩ := reflect_sum hp hy test
  exact lt_of_le_of_lt (csInf_le (below u v B)
    (show c*A ∈ feasible u v B from ⟨by positivity,_,Q,hq,hy',hw⟩)) lt

theorem high_radius (hu : 0 < u) (hv : u < v) (hB : 0 < B)
    (ha : optimum u v B < A) :
    ∃ b : ℝ, 0 < b ∧ b < B ∧ Admits u v A (exp b) := by
  obtain ⟨s,⟨hs,m,P,hp,hy,cmp⟩,lt⟩ := exists_lt_of_csInf_lt (feasible_exists hu hv hB) ha
  obtain ⟨T,ht,he⟩ := ends hu hv (B/2)
  let f : ℝ → Band (s+T) → ℝ := fun c x => P.mix u x - exp c * P.mix v x
  have near := compact_neg (z:=B) f (by unfold Function.uncurry f Profile.mix curve;fun_prop)
    (fun x => sub_neg.mpr (cmp x))
  obtain ⟨b,hb,hb',ok⟩ := ((show ∀ᶠ b : ℝ in 𝓝[<] B, b < B from self_mem_nhdsWithin).and
    (((lt_mem_nhds (half_lt_self hB) : ∀ᶠ b : ℝ in 𝓝 B, B/2 < b).and near).filter_mono
      nhdsWithin_le_nhds)).exists
  have p := (half_pos hB).trans hb'
  have strict : P.strict u v b := by
    intro x
    by_cases hx : |x| ≤ s+T
    · exact sub_neg.mp (ok ⟨x,abs_le.mp hx⟩)
    have : NeZero m := ⟨P.size.ne'⟩
    unfold Profile.mix
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    rw [mul_left_comm]
    apply mul_lt_mul_of_pos_left _ (hp i)
    apply lt_of_lt_of_le (sub_neg.mp (he (x-P.y i) (by
      have t := abs_add_le (x-P.y i) (P.y i)
      rw [sub_add_cancel] at t
      linarith [hy i])))
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb'.le) (exp_pos _).le
  have h : optimum u v b ≤ s := csInf_le (below u v b)
    (show s ∈ feasible u v b from ⟨hs,_,P,hp,hy,strict⟩)
  obtain ⟨μ,hμ,hm,hc⟩ := realized hu hv p
  exact ⟨b,p,hb,μ,hμ,hm.mono (fun _ e => e.trans (h.trans lt.le)),hc⟩

end GaussianRange