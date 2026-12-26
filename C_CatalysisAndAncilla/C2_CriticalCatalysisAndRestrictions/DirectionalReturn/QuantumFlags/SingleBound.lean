import QuantumFlags.TangentPath
import QuantumFlags.EffectScalars
import QuantumFlags.EffectRows

namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

theorem scalar_ceiling (u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : r^2 ≤ u*v)
    (ht : 0 < u+v) (p q : ℝ) (ep : p = 2/3*u + 2*w*r + 1/3*v)
    (eq : q = 1/3*u + 2*c*r + 2/3*v) :
    p * Real.log (p/q) ≤ (2/3*Real.log 2)*u - (1/3*Real.log 2)*v +
      (2*w - 10/3*w*Real.log 2)*r + eta*p := by
  obtain ⟨hp,hq,hs,hform⟩ := effect_scalars u v r hu hv hr ht
  rw [← ep] at hp
  rw [← eq] at hq
  have pos : 0 < q := lt_of_lt_of_le (by positivity) hq
  let z := p / q
  have hz : 0 < z := div_pos hp pos
  have pq : z*q = p := div_mul_cancel₀ _ pos.ne'
  have tangent := tangent_path z _ _ _ hz hform
  rw [show 2/3*u + 2*(w*r) + 1/3*v = p by linarith only [ep]] at tangent
  let delta := 4*w*Real.log 2/3 - c
  have he : 40*|delta| < eta := by
    unfold delta w c eta
    rw [abs_sub_comm]
    simpa only [show (10:ℝ)^8 = 100000000 by norm_num, show (10:ℝ)^6 = 1000000 by norm_num] using tangent_error
  have error : delta*(2*r) ≤ eta*q := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    calc
      _ ≤ |delta| * (40*q) :=
        mul_le_mul_of_nonneg_left (hs.trans (by linarith only [hq])) (abs_nonneg _)
      _ ≤ eta*q := by linarith only [mul_le_mul_of_nonneg_right he.le pos.le]
  have herr := mul_le_mul_of_nonneg_left error hz.le
  unfold delta at herr
  change p * Real.log z ≤ _
  linarith only [tangent, herr, ep, congrArg (z * ·) eq, pq, congrArg (eta * ·) pq]

theorem finite_ceiling {I : Type*} [Fintype I] (E : I → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hn : ∀ i, E i ≠ 0) (hs : ∑ i, E i = 1) :
    entropy (fun i => (rho * E i).trace.re) (fun i => (sigma * E i).trace.re) ≤
      Real.log 2 / 3 + eta := by
  obtain ⟨hu,hv,ht,hr,su,sv,sr,ep,eq⟩ := effect_rows E hp hn hs
  have sp : ∑ i, (rho * E i).trace.re = 1 := by
    simp_rw [ep]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum,su,sr,sv]
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    scalar_ceiling _ _ _ (hu i) (hv i) (hr i) (ht i) _ _ (ep i) (eq i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, su,sv,sr,sp] at h
  unfold entropy
  linarith only [h]

theorem single_ceiling {I : Type*} [Fintype I] (E : I → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) :
    entropy (fun i => (rho * E i).trace.re) (fun i => (sigma * E i).trace.re) ≤
      Real.log 2 / 3 + eta := by
  classical
  obtain ⟨h,e⟩ := zero_filter E hs
  rw [← e]
  exact finite_ceiling (fun i : {i // E i ≠ 0} => E i.1) (fun i => hp i.1)
    (fun i => i.2) h

end QuantumFlags
