import ShiftDisk

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter Topology Complex
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {F : ℂ → Space d} {w : ℂ} {M : Space d}

def DiskTrace (F : ℂ → Space d) (w : ℂ) (M : Space d) :=
  ∀ C : ℝ, 0 ≤ C → Tendsto F (𝓝[diskCone w C] w) (𝓝 M)

theorem ray_cone (hw : ‖w‖ = 1) :
    Tendsto (fun r : ℝ => (r:ℂ)*w) (𝓝[<] 1) (𝓝[diskCone w 1] w) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun r : ℝ => (r:ℂ)*w) 1 := by fun_prop
    simpa using h.continuousWithinAt (s := Set.Iio (1:ℝ)) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr hr'
  change r < 1 at hr
  change 0 < r at hr'
  have he : ‖(r:ℂ) * w‖ = r := by
    rw [norm_mul,hw,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr']
  refine ⟨he.trans_lt hr,?_⟩
  rw [he,show (r:ℂ)*w - w = ((r-1:ℝ):ℂ) * w by push_cast; ring,
    norm_mul,hw,mul_one,norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr)]
  linarith

theorem shifted_ray (c : ℝ) (hw : ‖w‖ = 1) (h : DiskTrace F (shiftDisk c w) M) :
    Tendsto (fun r : ℝ => F (shiftDisk c (r*w))) (𝓝[<] 1) (𝓝 M) := by
  obtain ⟨p,hp,bd⟩ := shiftDisk_gap c
  obtain ⟨L,S,hS,hL⟩ := (shiftDisk_analytic c hw.le).hasStrictFDerivAt.exists_lipschitzOnWith
  have ha : Tendsto (shiftDisk c) (𝓝[diskCone w 1] w)
      (𝓝[diskCone (shiftDisk c w) (L / p)] (shiftDisk c w)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(shiftDisk_analytic c hw.le).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hS] with z hz hs
    have hb := hL.dist_le_mul z hs w (mem_of_mem_nhds hS)
    rw [dist_eq_norm,dist_eq_norm] at hb
    refine ⟨shiftDisk_norm c hz.1,hb.trans ?_⟩
    rw [div_mul_eq_mul_div,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    exact hz.2.trans (by rw [one_mul,le_div_iff₀ hp,mul_comm];exact bd z hz.1)
  exact (h _ (by positivity : 0 ≤ (L:ℝ)/p)).comp (ha.comp (ray_cone hw))

theorem disk_traces (S : LineData d) :
    ∀ᵐ u : ℝ,
      DiskTrace (diskMatrix S.forward) (stripCoordinate (1 + I*u)) (edgeForward S u) ∧
      DiskTrace (diskMatrix S.backward) (stripCoordinate (1 + I*u)) (edgeBackward S u) ∧
      DiskTrace (diskMatrix S.forward) (stripCoordinate (-1 + I*u)) (edgeBackward S u)ᴴ ∧
      DiskTrace (diskMatrix S.backward) (stripCoordinate (-1 + I*u)) (edgeForward S u)ᴴ := by
  have hg : CircleAnalytic S.forward :=
    ⟨fun i j => S.pair.transposed.forward.1 j i, fun i j => S.pair.transposed.forward.2 j i⟩
  have hh : CircleAnalytic S.backward :=
    ⟨fun i j => S.pair.transposed.backward.1 j i, fun i j => S.pair.transposed.backward.2 j i⟩
  have ht := ((disk_matrix_boundary hg).and (disk_matrix_boundary hh)).and S.backward_mirror
  have hm := mirror_preserving.quasiMeasurePreserving.ae ht
  filter_upwards [arcInverse_ae ht,arcInverse_ae hm] with u hu hv
  let t := ((arcInverse u : ℝ) : BoundaryCircle)
  have ep : fourier 1 t = stripCoordinate (1 + I*u) := arcInverse_character u
  have em : fourier 1 (mirrorPoint t) = stripCoordinate (-1 + I*u) :=
    mirror_vertical_point u t ep
  obtain ⟨⟨p,q⟩,e⟩ := hu
  obtain ⟨⟨s,v⟩,f⟩ := hv
  rw [mirror_involution] at f
  rw [ep] at p q
  rw [em] at s v
  rw [e] at v
  have a : S.forward (mirrorPoint t) = (S.backward t)ᴴ := by rw [show S.backward t = _ from f,conjTranspose_conjTranspose]
  rw [a] at s
  exact ⟨p,q,s,v⟩

end LieMemory
