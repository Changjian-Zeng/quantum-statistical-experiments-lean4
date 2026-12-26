import GaussianBarrier
import GaussianThreshold
import GaussianCuts
noncomputable section
namespace GaussianRange
open Real Filter Topology LatticeReturn GaussianCuts AuxiliaryRadius FlagCriteria.Radius QuantumCommon
open scoped Kronecker
set_option maxHeartbeats 2000000

variable {C D : Step} {J A : ℝ}

theorem translate (E : Step) {J : ℝ} (h : E.G (1/2) = J) (n : ℕ)
    (g : ℝ → ℝ) (t : ℤ) :
    (∑ w : Fin n → E.I, √(word E n (1/2) w * word E n (-(1/2)) w) *
      g ((t:ℝ)-log (word E n (1/2) w / word E n (-(1/2)) w))) =
    exp (-(n:ℝ)*J) * sumAt E n t (fun i => g i) := by
  simpa only [sumAt,average,zero_add,Int.cast_add,Int.cast_neg,sub_eq_add_neg] using
    readout E h n (fun z => g ((t:ℝ)+z))

theorem all_tests (h : Contact C D J) {d n : ℕ} (hd : d ≤ n)
    {k : ℕ} {K : Register k} (hk : available C.diagonal D.diagonal d n K)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1/2) :
    ∃ g : ℝ → ℝ, Score l (exp (-information K)) g ∧
      ∀ t : ℤ, sumAt C n t (fun i => g i) ≤
        exp ((d:ℝ)*J) * sumAt D (n-d) t (fun i => g i) := by
  obtain ⟨a,Φ,H⟩ := hk
  change ∀ i, Φ.apply (BlockDiagMemory.tensorPowerMat (GaussianCuts.rows C i) n ⊗ₖ K i) =
    BlockDiagMemory.tensorPowerMat (GaussianCuts.rows D i) (n-d) ⊗ₖ K i at H
  simp only [powers] at H
  have p := H 0
  have q := H 1
  simp only [ite_true,one_ne_zero,ite_false] at p q
  obtain ⟨p₀,p₁,p₂,p₃,cmp⟩ := MeasuredRadius.channel_test hl hu (pos C n (1/2))
    (pos C n (-(1/2))) (pos D (n-d) (1/2)) (pos D (n-d) (-(1/2))) a Φ p q
  let g := fun t => MeasuredRadius.G l t (K 0) (K 1)
  refine ⟨g,⟨p₀,p₁,p₂,p₃⟩,fun t => ?_⟩
  have e := cmp (t:ℝ)
  rw [translate C h.left n g t,translate D h.right (n-d) g t] at e
  apply le_of_mul_le_mul_left _ (exp_pos (-(n:ℝ)*J))
  rw [← mul_assoc,← exp_add,show -(n:ℝ)*J + (d:ℝ)*J = -((n-d:ℕ):ℝ)*J by
    rw [Nat.cast_sub hd]; ring]
  exact e

theorem lower_all (h : Contact C D J) (d : ℕ) :
    lowerCuts C.diagonal D.diagonal d (optimum (C.variance 0) (D.variance 0) ((d:ℝ)*J)) := by
  intro b hb
  by_cases hp : 0 ≤ b
  · obtain ⟨s,hbs,hs⟩ := exists_between (show 2*b <
      optimum (C.variance 0) (D.variance 0) ((d:ℝ)*J) by linarith)
    obtain ⟨r,fail⟩ := split_radius (C.variance_pos 0) h.spread _ (by linarith : 0 ≤ s) hs
    obtain ⟨l,hl,hu,cut⟩ := reject C D d h.spread fail hp (by linarith)
    filter_upwards [cut,eventually_ge_atTop d] with n hn hd
    intro k K hk
    obtain ⟨g,hg,w⟩ := all_tests h hd hk hl.le hu
    exact (neg_lt_neg_iff.mp (exp_lt_exp.mp (hn _ g hg w))).le
  exact Eventually.of_forall fun _ _ _ hk =>
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (sqrt_nonneg _)).trans
      (information_nonneg hk.1)

theorem upper_all (h : Contact C D J) (hj : 0 < J) (d : ℕ) (hd : 0 < d) :
    classicalUpper C.diagonal D.diagonal d
      (optimum (C.variance 0) (D.variance 0) ((d:ℝ)*J)) := by
  intro b hb
  have hc := feasible_exists (C.variance_pos 0) h.spread
    (mul_pos (Nat.cast_pos.mpr hd : 0 < (d:ℝ)) hj)
  obtain ⟨r,⟨_,m,P,p,u,v⟩,hr⟩ := exists_lt_of_csInf_lt hc
    (show optimum (C.variance 0) (D.variance 0) ((d:ℝ)*J) < 2*b by linarith)
  exact P.upper h p u v b (by linarith)

theorem physical (h : Contact C D J) (hj : 0 < J) (d : ℕ) (hd : 0 < d) :
    radiusLimit C.diagonal D.diagonal d
      (optimum (C.variance 0) (D.variance 0) ((d:ℝ)*J)) :=
  radius_of_cuts _ _ d (lower_all h d) (upper_all h hj d hd)

end GaussianRange
