import QuantumCommon.EdgeShiftZero
import QuantumCommon.MaskReal
import QuantumCommon.SingularPairReal

/-! A positive common substate at a tight interior order forces
constant likelihood ratios on every shared diagonal letter. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p q : I → ℝ} {K L : Sq J} {x y s : ℝ}

theorem edge_weight_pos (hx : 0 < x) (hy : 0 < y) (s : ℝ) : 0 < edgeSeg x y s := by
  rw [edgeSeg,ite_eq_left (And.intro hx hy)]
  exact mul_pos hx (exp_pos _)

omit [DecidableEq J] in
theorem balanced_rigidity (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hh : ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin)
    (hx : 0 < x) (hy : 0 < y) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (he : ∑ i, edgeSeg (p i) (q i) s = edgeSeg x y s)
    (hm : ∀ t, edgeSeg x y s * realMass K L s t ≤
      realMass (diagonal (fun i => (p i:ℂ)) ⊗ₖ K) (diagonal (fun i => (q i:ℂ)) ⊗ₖ L)
        s (t - log (x/y))) :
    ∀ i, 0 < p i → 0 < q i → p i/q i = x/y := by
  obtain ⟨ha,ht,hb⟩ := real_decay hk hl hs hh
  let w := fun i => edgeSeg (p i) (q i) s
  let d := fun i => log (p i/q i) - log (x/y)
  have hnn (i : I) : 0 ≤ w i := by
    unfold w edgeSeg
    split
    · exact mul_nonneg (hp i) (exp_pos _).le
    · exact le_rfl
  have hsum (t : ℝ) : edgeSeg x y s * realMass K L s t ≤
      ∑ i, w i * realMass K L s (t + d i) := by
    refine ((hm t).trans (real_step_nn hk.1 hl.1 p q hp hq s _)).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show t - log (x/y) + log (p i/q i) = t + d i by unfold d; ring]
  intro i hi hj
  have hd := shift_normalized w d _ _ hnn (edge_weight_pos hx hy s)
    he ha ht hb hsum i (edge_weight_pos hi hj s)
  have h := congrArg Real.exp (sub_eq_zero.mp hd)
  rwa [Real.exp_log (div_pos hi hj),Real.exp_log (div_pos hx hy)] at h

omit [DecidableEq J] in
theorem substate_rigidity {U : Type} [Fintype U] [DecidableEq U]
    {A B W : Sq U} (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hh : ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin)
    (hx : 0 < x) (hy : 0 < y) (hw : IsQuantumState W)
    (ha : (A - (x:ℂ) • W).PosSemidef) (hb : (B - (y:ℂ) • W).PosSemidef)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (he : ∑ i, edgeSeg (p i) (q i) s = edgeSeg x y s)
    (h : PositiveExact (binaryRows (A ⊗ₖ K) (B ⊗ₖ L))
      (binaryRows (diagonal (fun i => (p i:ℂ)) ⊗ₖ K) (diagonal (fun i => (q i:ℂ)) ⊗ₖ L))) :
    ∀ i, 0 < p i → 0 < q i → p i/q i = x/y :=
  balanced_rigidity hk hl hh hx hy hp hq hs he (real_lower hk hl h hx hy hw ha hb s)

end QuantumCommon
