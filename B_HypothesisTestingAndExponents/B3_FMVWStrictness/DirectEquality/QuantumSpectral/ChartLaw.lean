import QuantumSpectral.HalfAxis
import QuantumSpectral.LinearPeakChartHull
import QuantumSpectral.MetricGapChartLift
import QuantumSpectral.FarThreshold

/-! Invertible experiments represent membership in a polynomial hull. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {P W : Space (m+1)} {K : Set (Space (m+1))}

theorem chart_family (hm : 0 < m) (hp : Corner P) (hk : K.Nonempty)
    (sub : K ⊆ columnBall P) : StateFamily (chartAlt P '' K) := by
  refine ⟨hk.image _,?_⟩
  rintro _ ⟨Z,hZ,rfl⟩
  exact chartAlt_state hm hp (sub hZ)

theorem chart_compact (P : Space (m+1)) (ck : IsCompact K) :
    IsCompact (chartAlt P '' K) := by
  apply ck.image
  unfold chartAlt
  simp only [← Matrix.star_eq_conjTranspose]
  fun_prop

theorem chart_contact (hp : Corner P) (sub : K ⊆ columnBall P)
    (hr : Real.exp (-r) ≤ 1/4) {Y : Space (m+1)}
    (hy : Y ∈ gramSet (pool (chartAlt P '' K) r)) : ‖(P*Y).trace‖ ≤ 1/2 := by
  obtain ⟨B,hb,w⟩ := hy
  rw [pool_split] at hb
  rcases hb with ⟨D,hD,rfl⟩|⟨Z,hz,rfl⟩
  · have k := sq_le_of_gram w
    change sq Y ≤ (Real.exp (-r) • D).trace.re at k
    rw [trace_smul,hD.2,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one] at k
    exact (chart_unit_face hp (k.trans hr)).1
  · exact (chart_alt_face hp (sub hz) w).1

theorem chart_law (hm : 0 < m) (hp : Corner P) (hk : K.Nonempty)
    (ck : IsCompact K) (sub : K ⊆ columnBall P) (hw : W ∈ columnBall P)
    (hr : Real.exp (-r) ≤ 1/4) :
    let A := chartNull P W
    let T := chartAlt P '' K
    strongRate {A} T r ≤ r - Real.log 2 ∧
    (strongRate {A} T r = r - Real.log 2 ↔ W ∈ hull K) ∧
    ((1/2:ℝ) • A ∈ bareRegion T ↔ W ∈ hull K) := by
  let A := chartNull P W
  let T := chartAlt P '' K
  have ht := chart_family hm hp hk sub
  have ct := chart_compact P ck
  have ha := chartNull_state hm hp hw
  obtain ⟨F,poly,hf,tr,col,feas⟩ := chart_lift hm hp hw
  let X := F W
  have ne : X ≠ (1/2:ℝ) • P := by
    intro e
    have t : (X*Xᴴ).trace = ((1/2:ℝ) • A).trace := congrArg Matrix.trace hf
    rw [e,conjTranspose_smul,star_trivial,hp.star,Matrix.smul_mul,Matrix.mul_smul,
      hp.idem,trace_smul,trace_smul,hp.tr,trace_smul,
      show A.trace = 1 from ha.2] at t
    norm_num [Complex.real_smul] at t
  let p (Y : Space (m+1)) := (2:ℂ) * (P*Y).trace
  have pp : Poly p := by
    apply (Poly.const _).mul
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
    apply poly_sum
    intro i
    apply poly_sum
    intro j
    exact (Poly.const _).mul (Poly.entry j i)
  have lin (u : ℝ) : p (u • F W) = (u:ℂ) := by
    unfold p
    rw [Matrix.mul_smul,trace_smul,tr,Complex.real_smul]
    ring
  have bd : ∀ Y ∈ gramSet (pool T r), ‖p Y‖ ≤ 1 := by
    intro Y hY
    have b := chart_contact hp sub hr hY
    unfold p
    rw [norm_mul]
    norm_num
    linarith
  have up := half_axis_upper ha ht ct hf p pp lin bd
  have small : W ∈ hull K → X ∈ hull (gramSet T) := by
    intro h
    apply poly.hull_map _ h
    exact fun Z hz => ⟨_,mem_image_of_mem _ hz,feas Z (sub hz)⟩
  have incl : X ∈ hull (gramSet T) → X ∈ hull (gramSet (pool T r)) := by
    intro h g pg a hg
    apply h g pg a
    rintro Y ⟨D,hD,t⟩
    exact hg Y ⟨D,pool_inclusion T r hD,t⟩
  have necessary : X ∈ hull (gramSet (pool T r)) → W ∈ hull K := by
    intro hx
    have v := chart_necessary hm hp hk ck sub hr hx tr ne
    unfold X at v
    rwa [col,smul_smul,inv_mul_cancel₀ (slope_pos hm).ne',one_smul] at v
  refine ⟨up.1,up.2.trans ⟨necessary,fun h => incl (small h)⟩,?_⟩
  have hg := gram_hull (X := F W) ht.1 ct (fun D hd => (ht.2 D hd).1)
  rw [hf] at hg
  exact ⟨fun h => necessary (incl (hg.mpr h.2)),
    fun h => ⟨ha.1.smul (by norm_num : (0:ℝ) ≤ 1/2),hg.mp (small h)⟩⟩

end QuantumSpectral
