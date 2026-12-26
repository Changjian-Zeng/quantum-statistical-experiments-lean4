import QuantumSpectral.StrongEquator
import QuantumSpectral.StrongClosure
import QuantumSpectral.OrderNet

noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality Filter Topology
open scoped MatrixOrder ComplexOrder

def equatorRoots (k : ℕ) : Set (Space 2) :=
  equatorPoint '' {z : Circle | (z:ℂ)^k = 1}

private def difference {d : ℕ} (p q : Fin d) (i : Fin d) : ℂ :=
  (if i = p then 1 else 0) - (if i = q then 1 else 0)

private theorem difference_sum {d : ℕ} (p q : Fin d) (f : Fin d → ℂ) :
    ∑ i, f i * difference p q i = f p - f q := by
  simp [difference, mul_sub, Finset.sum_sub_distrib]

private theorem difference_star {d : ℕ} (p q i : Fin d) :
    star (difference p q i) = difference p q i := by
  simp [difference]

private theorem difference_effect {d : ℕ} {p q : Fin d} (hpq : p ≠ q) :
    Eff ((2:ℝ)⁻¹ • vecMulVec (difference p q) (star (difference p q))) := by
  let v := difference p q
  have tr : (vecMulVec v (star v)).trace = 2 := by
    simp only [Matrix.trace,diag_apply,vecMulVec_apply, Pi.star_apply, v, difference_star]
    rw [difference_sum]
    norm_num [difference,hpq,hpq.symm]
  apply state_effect ((posSemidef_vecMulVec_self_star v).smul (by positivity : (0:ℝ) ≤ 2⁻¹))
  rw [trace_smul, tr, Complex.real_smul]
  norm_num

private theorem difference_value {d : ℕ} (p q : Fin d) (w : Fin d → ℂ) :
    expectation (vecMulVec w (star w))
      ((2:ℝ)⁻¹ • vecMulVec (difference p q) (star (difference p q))) =
      (2:ℝ)⁻¹ * ((w p - w q) * (star (w p) - star (w q))).re := by
  rw [expectation, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  congr 2
  let v := difference p q
  have step (i) : ∑ j, w i * star (w j) * (v j * v i) =
      (w i * (star (w p) - star (w q))) * v i := by
    rw [← difference_sum p q (fun j => star (w j)), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by dsimp [v]; ring
  simp only [Matrix.trace,diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
    difference_star]
  rw [Finset.sum_congr rfl fun i _ => step i, difference_sum, sub_mul]

/-- The difference of the two constant words vanishes on every sampled phase. -/
theorem equator_roots_test {k : ℕ} (hk : 0 < k) :
    ∃ f, Readout 2 k f ∧ f (phaseState 0) = (2:ℝ)⁻¹ ∧ ∀ Y ∈ equatorRoots k, f Y = 0 := by
  let p := (tupleEquivPow 2 k).symm (fun _ => 0)
  let q := (tupleEquivPow 2 k).symm (fun _ => 1)
  have hp : phaseWeight k p = 0 := by simp [phaseWeight,p]
  have hq : phaseWeight k q = k := by simp [phaseWeight,q]
  have ne : p ≠ q := fun h => hk.ne ((hp.symm.trans (congrArg (phaseWeight k) h)).trans hq)
  let A := (2:ℝ)⁻¹ • vecMulVec (difference p q) (star (difference p q))
  let f (X : Space 2) := expectation (matTensorPow X k) A
  have hf : Readout 2 k f := ⟨A,difference_effect ne,fun _ _ => rfl⟩
  have law (z : ℂ) : f (phaseState z) =
      (2:ℝ)⁻¹ * ((1 - z^k) * (1 - star (z^k))).re := by
    unfold f A
    rw [phase_tensor, difference_value]
    simp [phaseVector,hp,hq]
  refine ⟨f,hf,by rw [law]; simp [zero_pow hk.ne'],?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change (z:ℂ)^k = 1 at hz
  rw [equatorPoint,hf.trial.scaling (X := phaseFamily z) (phase_positive z) (by positivity),
    phaseFamily, law, hz]
  simp

theorem equator_roots {F : Set (Space 2)} {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (sub : F ⊆ equatorRoots k) (r : ℝ) :
    StrongFeasible {phaseState 0} F n r (2:ℝ)⁻¹ := by
  obtain ⟨f,hf,half,zero⟩ := equator_roots_test hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨_,hf.mul (readout_one 2 l),?_,?_⟩
  · rintro _ rfl
    simp [phase_center_trace, half]
  · intro Y hY
    rw [zero Y (sub hY),zero_mul]
    exact (Real.exp_pos _).le

theorem equator_roots_limit {F : ℕ → Set (Space 2)}
    (h : ∀ n, 0 < n → (F n).Nonempty ∧ ∃ k, 0 < k ∧ k ≤ n ∧ F n ⊆ equatorRoots k)
    (r : ℝ) :
    Tendsto (fun n : ℕ => -Real.log (bestSuccess {phaseState 0} (F n) n r) / n)
      atTop (𝓝 0) := by
  have top : Tendsto (fun n : ℕ => -Real.log ((2:ℝ)⁻¹) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) top ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨ne,k,_,_,sub⟩ := h n hn
    have ht : StateFamily (F n) := by
      refine ⟨ne,fun Y hY => equator_family.2 Y ?_⟩
      obtain ⟨z,_,e⟩ := sub hY
      exact ⟨z,e⟩
    have b := best_bounds phase_center_family ht n r
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos b.1.le b.2)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨_,k,hk,hkn,sub⟩ := h n hn
    have b := (equator_roots hk hkn sub r).le_best phase_center_family
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity) b))
      (Nat.cast_nonneg n)

end QuantumSpectral
