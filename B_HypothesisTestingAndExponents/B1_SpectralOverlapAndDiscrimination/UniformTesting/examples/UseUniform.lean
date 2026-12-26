import QuantumSpectral
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

variable {I J : Type} [Nonempty I] [Nonempty J]
  {X : I → Space m} {Y : J → Space m}
  (kx : IsCompact (range X)) (ky : IsCompact (range Y))
  (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
include kx ky hx hy

theorem continuous_rate_readout :
    (∀ r : ℝ, compactRate X Y false r = compactRate X Y true r) ↔
    ∃ v : ℝ × ℝ → ℝ, Continuous v ∧ ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun (n : ℕ) z =>
        (blockLoss (range X) (range Y) z.1 z.2 n)^(1/(n:ℝ))) v atTop K :=
  (rational_rates_iff kx ky hx hy).trans
    (rational_uniform_iff kx ky (range_nonempty X) (range_nonempty Y)
      (forall_mem_range.mpr hx) (forall_mem_range.mpr hy))

theorem physical_rate_minimum
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (r : ℝ) :
    ∃ i j, ∀ o, compactRate X Y o r = hoeffding (X i) (Y j) r := by
  obtain ⟨i,j,e⟩ := hoeffding_minimum kx ky hx hy r
  exact ⟨i,j,fun o => (compact_commuting_formula kx ky hx hy cx cy o r).trans e⟩

theorem finite_approximation_or_gap :
    (∀ M ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc (-M) M, ∀ r ∈ Icc (-M) M,
      ∃ i j, (blockLoss (range X) (range Y) d r n)^(1/(n:ℝ)) ≤
        (blockLoss {X i} {Y j} d r n)^(1/(n:ℝ)) + ε) ↔
    ¬ ∃ q a b : ℚ, 0 < (a:ℝ) ∧ (a:ℝ) < b ∧
      (∀ᶠ n : ℕ in atTop, ∀ i j, blockLoss {X i} {Y j} q 0 n ≤ (a:ℝ)^n) ∧
      ∃ᶠ n : ℕ in atTop, (b:ℝ)^n ≤ blockLoss (range X) (range Y) q 0 n := by
  rw [← rational_gap_iff kx ky hx hy,not_not,uniform_moving_criterion kx ky hx hy]

section Endpoints
omit kx ky hx hy
variable (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
    (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
include ks kr ns nr cs cr

theorem critical_readout
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) :
    ∃ u : ℝ, Tendsto (fun n : ℕ =>
      (blockLoss S R d r n)^(1/(n:ℝ))) atTop (𝓝 u) ∧
      u = sInf {v : ℝ | ∃ t : ℝ, 0 < t ∧
        ExactSlice (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t ∧ v=t^2} ∧
      LossBound S R d r (Real.sqrt u) ∧
      (u = 0 → ∀ n : ℕ, 0 < n → blockLoss S R d r n = 0) ∧
      (0 < u → QuadraticSlices (leftDomain (rootAt d '' S))
        (rightDomain (rootAt r '' R)) (Real.sqrt u) ∧
        SparseSlices (leftDomain (rootAt d '' S))
          (rightDomain (rootAt r '' R)) (Real.sqrt u)) := by
  obtain ⟨_,_,u,_,h,up⟩ := uniform_hardest ks kr ns nr hs hr cs cr d r
  have nn := blockLoss_nonneg_psd ks kr ns nr hs hr d r
  have hu : 0 ≤ u := ge_of_tendsto h (Eventually.of_forall fun n => Real.rpow_nonneg (nn n) _)
  have hb : LossBound S R d r (Real.sqrt u) := by
    refine ⟨32, by norm_num,2*m, fun n hn => ?_⟩
    rw [pow_mul (Real.sqrt u),Real.sq_sqrt hu]
    exact up n hn
  refine ⟨u,h,h.limsup_eq.symm.trans (exact_inf_psd ks kr ns nr hs hr d r),hb,?_,?_⟩
  · intro e n hn
    have z := up n hn
    rw [e,zero_pow hn.ne',mul_zero] at z
    exact le_antisymm z (nn n)
  · intro hp
    obtain ⟨a,b⟩ := quadratic_iff_loss_psd ks kr ns nr hs hr d r (Real.sqrt_pos.mpr hp)
    exact ⟨a.mp hb,b.mp hb⟩

theorem faithful_precision [Nonempty (Fin m)]
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      |Real.log (blockLoss S R d r n) / n - 2 * Real.log (pathRadius S R d r)| ≤
        K * Real.log ((n:ℝ)+1) / n := by
  obtain ⟨u,h,_,hb,_⟩ := critical_readout ks kr ns nr cs cr
    (fun X e => (hs X e).posSemidef) (fun Y e => (hr Y e).posSemidef) d r
  have e := tendsto_nhds_unique h
    (path_limit (Interpolation.slice_all m) ks kr ns nr hs hr d r)
  rw [e, Real.sqrt_sq (pathRadius_pos ks kr ns nr hs hr d r).le] at hb
  exact (critical_equivalences ks kr ns nr hs hr d r).2.1.mp hb
end Endpoints

section Ancillary
omit kx ky hx hy
variable {k : ℕ} {U V : Set (Space (m*k))}
  (ks : IsCompact S) (kr : IsCompact R) (ns : S.Nonempty) (nr : R.Nonempty)
  (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef)
  (cs : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
  (cr : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X)
include ks kr ns nr hs hr cs cr

theorem auxiliary_precision (hm : 0 < m) (ku : IsCompact U) (kv : IsCompact V)
    (us : AuxiliaryImage S U) (vr : AuxiliaryImage R V)
    (joint : ∀ X ∈ S, ∀ Y ∈ R, ∃ A : Space k,
      A.PosSemidef ∧ A.trace = 1 ∧ matTensor X A ∈ U ∧ matTensor Y A ∈ V)
    (d r : ℝ) :
    ∃ X ∈ U, ∃ Y ∈ V, ∃ v : ℝ,
      Tendsto (fun n : ℕ => (blockLoss {X} {Y} d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (blockLoss U V d r n)^(1/(n:ℝ))) atTop (𝓝 v) ∧
      ∀ n : ℕ, 0 < n → blockLoss U V d r n ≤ 2 * ((n+m-1).choose (m-1) : ℝ)^2 * v^n := by
  obtain ⟨X,hX,Y,hY,v,lim,h,g⟩ :=
    local_auxiliary_hardest ks kr ns nr hs hr cs cr ku kv us vr joint d r
  obtain ⟨_,_,w,_,gw,up⟩ := exact_hardest ks kr ns nr hs hr cs cr hm d r
  rw [tendsto_nhds_unique gw g] at up
  exact ⟨X,hX,Y,hY,v,lim,h, fun n hn =>
    (blockLoss_auxiliary_le ks kr ns nr hs hr us vr ⟨X,hX⟩ ⟨Y,hY⟩ d r n).trans (up n hn)⟩

theorem auxiliary_multiples (hm : 0 < m)
    (us : AuxiliaryImage S U) (vr : AuxiliaryImage R V)
    (joint : ∀ X ∈ S, ∀ Y ∈ R, ∃ A : Space k,
      A.PosSemidef ∧ A.trace = 1 ∧ matTensor X A ∈ U ∧ matTensor Y A ∈ V)
    (d r : ℝ) (n : ℕ) :
    ∃ X ∈ U, ∃ Y ∈ V, ∀ j : ℕ, 0 < j →
      (blockLoss U V d r n / (2 * ((n+m-1).choose (m-1) : ℝ)^2))^j ≤
        blockLoss {X} {Y} d r (j*n) := by
  obtain ⟨x,y,p⟩ := exact_amplification ks kr ns nr hs hr cs cr hm d r n
  obtain ⟨A,ha,ta,ua,va⟩ := joint _ x.property _ y.property
  have nu : U.Nonempty := ⟨_,ua⟩
  have nv : V.Nonempty := ⟨_,va⟩
  have a := auxiliary_image_positive hs us
  have b := auxiliary_image_positive hr vr
  have z : 0 ≤ blockLoss U V d r n := by
    have pu := positive_left (rootAt d '' U) n
    have pv := positive_right (rootAt r '' V) n
    rw [left_root_psd U a] at pu
    rw [right_root_psd V b] at pv
    apply Real.sInf_nonneg
    rintro _ ⟨T,ht,q⟩
    obtain ⟨P,hP⟩ : (blockRows U d n).Nonempty := nu.image _
    obtain ⟨Q,hQ⟩ : (blockRows V r n).Nonempty := nv.image _
    exact (risk_nonnegative (pu P hP) (pv Q hQ) ht).trans (q P hP Q hQ)
  refine ⟨_,ua,_,va,fun j hj => ?_⟩
  rw [pair_auxiliary ha ta]
  exact (pow_le_pow_left₀ (div_nonneg z (by positivity)) (div_le_div_of_nonneg_right
    (blockLoss_auxiliary_le ks kr ns nr hs hr us vr nu nv d r n) (by positivity)) j).trans (p j hj)
end Ancillary

end QuantumSpectral

#print axioms QuantumSpectral.continuous_rate_readout
#print axioms QuantumSpectral.physical_rate_minimum
#print axioms QuantumSpectral.finite_approximation_or_gap
#print axioms QuantumSpectral.critical_readout
#print axioms QuantumSpectral.faithful_precision
#print axioms QuantumSpectral.auxiliary_precision
#print axioms QuantumSpectral.auxiliary_multiples
