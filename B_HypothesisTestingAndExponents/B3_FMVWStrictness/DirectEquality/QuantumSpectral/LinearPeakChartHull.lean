import QuantumSpectral.LinearPeakChart
import QuantumSpectral.MetricGapChart
import QuantumSpectral.FarThresholdColumn

/-! Pulling a contact point back to the original column hull, including the endpoint. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {P X Y : Space (m+1)} {K : Set (Space (m+1))} {r : ℝ}

private theorem scaled_quarter {B : Space (m+1)} (hb : B ∈ flatStates (m+1))
    (hy : Y*Yᴴ ≤ Real.exp (-r) • B) (hr : Real.exp (-r) ≤ 1/4) : sq Y ≤ 1/4 := by
  have k := sq_le_of_gram hy
  rw [trace_smul,hb.2,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one] at k
  exact k.trans hr

private theorem chart_trace_poly (P : Space (m+1)) :
    Poly (fun Y => (P*Y).trace) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  apply poly_sum
  intro i
  apply poly_sum
  intro j
  exact (Poly.const _).mul (Poly.entry j i)

private theorem chart_alt_compact (P : Space (m+1)) (ck : IsCompact K) :
    IsCompact (chartAlt P '' K) := by
  apply ck.image
  unfold chartAlt
  simp only [← Matrix.star_eq_conjTranspose]
  fun_prop

theorem chart_necessary (hm : 0 < m) (hp : Corner P) (hk : K.Nonempty)
    (ck : IsCompact K) (sub : K ⊆ columnBall P) (hr : Real.exp (-r) ≤ 1/4)
    (hx : X ∈ hull (gramSet (pool (chartAlt P '' K) r))) (he : (P*X).trace = (1/2:ℂ))
    (ne : X ≠ (1/2:ℝ) • P) : (slope m)⁻¹ • ((1-P)*X*P) ∈ hull K := by
  let T := chartAlt P '' K
  have ht : StateFamily T := by
    refine ⟨hk.image _,?_⟩
    rintro _ ⟨Z,hz,rfl⟩
    exact chartAlt_state hm hp (sub hz)
  have ct : IsCompact T := chart_alt_compact P ck
  let g (Y : Space (m+1)) := (2:ℂ) * (P*Y).trace
  have pg : Poly g := (Poly.const 2).mul (chart_trace_poly P)
  have atX : g X = 1 := by unfold g; rw [he]; norm_num
  have fixed (Y : Space (m+1)) (h : g Y = 1) : (P*Y).trace = (1/2 : ℂ) := by
    unfold g at h
    exact (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr ((mul_comm _ _).trans h)
  have bound : ∀ Y ∈ gramSet (pool T r), ‖g Y‖ ≤ 1 := by
    rintro Y ⟨B,hb,hy⟩
    have u : ‖(P*Y).trace‖ ≤ 1/2 := by
      rw [pool_split] at hb
      rcases hb with ⟨W,hw,rfl⟩ | ⟨Z,hz,rfl⟩
      · exact (chart_unit_face hp (scaled_quarter hw hy hr)).1
      · exact (chart_alt_face hp (sub hz) hy).1
    rw [show g Y = (2:ℂ) * (P*Y).trace from rfl,norm_mul,Complex.norm_ofNat]
    linarith
  have first := hull_peak_face (compact_grams (pool_compact ht ct r) (pool_pos ht r))
    hx pg bound atX
  let E := {Y ∈ gramSet T | g Y = 1}
  have ce : IsCompact E := (compact_grams ct (fun Z hz => (ht.2 Z hz).1)).inter_right
    (isClosed_eq pg.cont continuous_const)
  have pt : X ∈ hull (insert ((1/2:ℝ) • P) E) := by
    intro p pp b hb
    apply first p pp b
    rintro Y ⟨⟨B,hB,hy⟩,eq⟩
    rw [pool_split] at hB
    rcases hB with ⟨W,hw,rfl⟩ | h
    · exact hb Y (Or.inl ((chart_unit_face hp (scaled_quarter hw hy hr)).2 (fixed Y eq)))
    · exact hb Y (Or.inr ⟨⟨B,h,hy⟩,eq⟩)
  have ex := hull_erase_point ce pt ne
  let F (Y : Space (m+1)) := (slope m)⁻¹ • ((1-P)*Y*P)
  have pf : MatrixPoly F :=
    (((MatrixPoly.const _).mul MatrixPoly.id).mul (MatrixPoly.const _)).smul _
  apply pf.hull_map _ ex
  rintro Y ⟨⟨_,⟨Z,hz,rfl⟩,hy⟩,eq⟩
  have col := ((chart_alt_face hp (sub hz) hy).2 (fixed Y eq)).2
  unfold F
  rwa [col,smul_smul,inv_mul_cancel₀ (slope_pos hm).ne',one_smul]

end QuantumSpectral

#print axioms QuantumSpectral.chart_necessary
