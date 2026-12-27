import GlueMap
import FcbJoint.DiskMean
import FcbJoint.ShiftLimit
import ArcNull
import OpenEdge

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Topology Complex
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

theorem matching_unitary {A B C D E F : Space d}
    (h₂ : B * A = 1) (h₃ : C * D = 1) (h₄ : E * F = 1)
    (h : A * Aᴴ = C * (E * Eᴴ) * Cᴴ) :
    B * C * E ∈ unitaryGroup (Fin d) ℂ ∧ Aᴴ * Dᴴ * Fᴴ = B * C * E := by
  have hu : (B * C * E) * (B * C * E)ᴴ = 1 := by
    rw [conjTranspose_mul,conjTranspose_mul]
    calc
      _ = B * (C * (E * Eᴴ) * Cᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [← h,← Matrix.mul_assoc,h₂,Matrix.one_mul,← conjTranspose_mul,h₂,conjTranspose_one]
  have hv : (B * C * E) * (F * D * A) = 1 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (B * C),h₄,Matrix.mul_one,
      Matrix.mul_assoc B,h₃,Matrix.mul_one,h₂]
  have hw := left_inv_eq_right_inv (mul_eq_one_comm.mp hu) hv
  refine ⟨mem_unitaryGroup_iff.mpr hu,?_⟩
  have he := congrArg Matrix.conjTranspose hw.symm
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc] at he
  exact he

theorem glue_boundary (R S T : LineData d) (c : ℝ)
    (hm : ∀ᵐ u : ℝ, R.P u = edgeForward S u * T.P (u-c) * (edgeForward S u)ᴴ) :
    ∀ᵐ u : ℝ, ∃ M ∈ unitaryGroup (Fin d) ℂ,
      M = edgeBackward R u * edgeForward S u * edgeForward T (u-c) *
        (diskMatrix T.forward (shiftDisk c 0))ᴴ ∧
      ∀ w : ℂ, w = stripCoordinate (1 + I*u) ∨ w = stripCoordinate (-1 + I*u) →
        Tendsto (fun r : ℝ => glueMap R S T c (r * w)) (𝓝[<] 1) (𝓝 M) := by
  have sub_preserve : MeasurePreserving (fun u : ℝ => u - c) volume volume := by
    simp only [sub_eq_add_neg]
    exact measurePreserving_add_right volume (-c)
  have ht := sub_preserve.quasiMeasurePreserving.ae
    ((disk_traces T).and (edge_traces T))
  filter_upwards [disk_traces R,disk_traces S,edge_traces R,edge_traces S,ht,hm]
    with u hr hs er es h hu
  obtain ⟨tt,et⟩ := h
  have eq : edgeForward R u * (edgeForward R u)ᴴ =
      edgeForward S u * (edgeForward T (u-c) * (edgeForward T (u-c))ᴴ) * (edgeForward S u)ᴴ := by
    rw [er.2.2.2.2,hu,et.2.2.2.2]
  obtain ⟨un,ue⟩ := matching_unitary er.2.2.2.1 es.2.2.1 et.2.2.1 eq
  let V := diskMatrix T.forward (shiftDisk c 0)
  have uni : Vᴴ ∈ unitaryGroup (Fin d) ℂ := by
    apply mem_unitaryGroup_iff.mpr
    change Vᴴ * (Vᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (shifted_unitary T c)
  refine ⟨_,(unitaryGroup (Fin d) ℂ).mul_mem un uni,rfl,?_⟩
  rintro w (rfl|rfl)
  · have ray := ray_cone (stripCoordinate_right u)
    have t := tt.1
    have sh : shiftDisk c (stripCoordinate (1 + I*u)) = stripCoordinate (1 + I*(u-c:ℝ)) := by
      rw [shiftDisk_strip c (by simp)]
      congr 1
      push_cast
      ring
    rw [← sh] at t
    exact ((((hr.2.1 1 zero_le_one).comp ray).mul ((hs.1 1 zero_le_one).comp ray)).mul
      (shifted_ray c (stripCoordinate_right u) t)).mul_const Vᴴ
  · have ray := ray_cone (stripCoordinate_left u)
    have t := tt.2.2.1
    have sh : shiftDisk c (stripCoordinate (-1 + I*u)) = stripCoordinate (-1 + I*(u-c:ℝ)) := by
      rw [shiftDisk_strip c (by simp)]
      congr 1
      push_cast
      ring
    rw [← sh] at t
    rw [← ue]
    exact ((((hr.2.2.2 1 zero_le_one).comp ray).mul ((hs.2.2.1 1 zero_le_one).comp ray)).mul
      (shifted_ray c (stripCoordinate_left u) t)).mul_const Vᴴ

theorem glue_ae (R S T : LineData d) (c : ℝ)
    (hm : ∀ᵐ u : ℝ, R.P u = edgeForward S u * T.P (u-c) * (edgeForward S u)ᴴ) :
    ∀ᵐ u : ℝ, edgeForward R u =
      edgeForward S u * edgeForward T (u-c) * (diskMatrix T.forward (shiftDisk c 0))ᴴ := by
  have b := glue_boundary R S T c hm
  have h := disk_unitary_limit (glueMap_analytic R S T c) (glueMap_bounded R S T c)
    (glueMap_zero R S T c) (real_edges_ae (by
      filter_upwards [b] with u hu
      obtain ⟨M,hM,_,he⟩ := hu
      exact fun t ht => ⟨M,hM,he _ ht⟩))
  filter_upwards [strip_right_ae h,b,edge_traces R] with u hu hv er
  obtain ⟨t,ht,h₁⟩ := hu
  obtain ⟨M,_,he,h₂⟩ := hv
  have eq := tendsto_nhds_unique (h₂ (fourier 1 t) (Or.inl ht)) h₁
  rw [he] at eq
  have e := congrArg (fun Z => edgeForward R u * Z) eq
  simp only [← Matrix.mul_assoc,er.2.2.1,Matrix.one_mul,Matrix.mul_one] at e
  exact e.symm

end LieMemory
