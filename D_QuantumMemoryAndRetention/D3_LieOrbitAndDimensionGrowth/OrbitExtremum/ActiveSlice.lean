import LocalSlice
import ChartSmooth
import FullSites

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator
variable {d h p k : ℕ} {X : Fin h → Space d}

theorem retain_slice {g : Coordinates k → Coordinates p} (hs : ContDiffAt ℝ 2 g 0)
    {T : Coordinates p → Prop} (h : ∀ᶠ x in 𝓝 0, T (g x)) :
    ∃ b : Coordinates k → Coordinates p, Continuous b ∧ ContDiffAt ℝ 2 b 0 ∧
      (∀ x, T (b x)) ∧ b =ᶠ[𝓝 0] g := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.and (hs.eventually (by norm_num)))
  let f (x : Coordinates k) := (r / max r ‖x‖) • x
  have pos (x : Coordinates k) : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
  have cf : Continuous f := (continuous_const.div (continuous_const.max continuous_norm)
    (fun x => (pos x).ne')).smul continuous_id
  have sub (x) : f x ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff]
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (pos x)),div_mul_eq_mul_div,
      div_le_iff₀ (pos x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have eq : g ∘ f =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Coordinates k) hr] with x hx
    simp only [Function.comp_apply,f,max_eq_left (mem_closedBall_zero_iff.mp hx),
      div_self hr.ne',one_smul]
  refine ⟨g ∘ f,continuous_iff_continuousAt.mpr ?_,hs.congr_of_eventuallyEq eq,
    fun x => (he (sub x)).1,eq⟩
  exact fun x => (he (sub x)).2.continuousAt.comp cf.continuousAt

set_option maxHeartbeats 900000 in
theorem active_slice (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let p := finrank ℝ (directions X a)
    let k := 2 * exponent X a
    ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d) (b : Coordinates k → Coordinates p)
        (L : Space d) (Y : Fin k → Space d),
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
      Continuous b ∧ ContDiffAt ℝ 2 b 0 ∧
      (∀ x, ∃ Q : PulseData X a, Q.Z = pulseLog X a P.Z j D (1,b x) ∧
        Q.K = P.K ∪ ⋃ i, tsupport (D i)) ∧
      L.IsHermitian ∧ IsFaithfulState (gibbs L) ∧
      degree (directions X a) (gibbs L) = k ∧
      LinearIndependent ℝ (fun i => action (Y i) (gibbs L)) ∧
      ∀ᶠ x in 𝓝 0, anchor (X a) + doubledField (lineField S) (1,b x) = L + tangent Y x := by
  intro p k
  obtain ⟨P,j,y,D,S,_,_,_,hs,_,_,ch⟩ := full_sites hf a
  obtain ⟨r,t,_,_,_,_,all,z,hz,_,_,_,hg,_,rank,_⟩ := ch 1 zero_lt_one
  obtain ⟨Y,li⟩ := independent_orbit rank
  have sm := chart_smooth P j D S hs r (fun u hu => (all u hu).1) hz
  obtain ⟨g,hg₀,hsm,he⟩ := local_slice sm (all z hz).2.1 Y
  have ho : ∀ᶠ x in 𝓝 0, g x ∈ amplitudeBox p t :=
    hsm.continuousAt.eventually ((amplitude_open t).mem_nhds (hg₀.symm ▸ hz))
  obtain ⟨b,hb,bs,bt,eq⟩ := retain_slice (T := fun v => v ∈ amplitudeBox p t) hsm ho
  let L := anchor (X a) + doubledField (lineField S) (1,z)
  have heq (u : Coordinates p) (h : u ∈ amplitudeBox p t) :
      anchor (X a) + doubledField (lineField S) (1,u) = anchor (X a) + (r u).val :=
    (all u h).1
  have hl : L.IsHermitian := by
    unfold L
    rw [heq z hz]
    exact slice_hermitian X a (r z)
  refine ⟨P,j,y,D,S,b,L,(fun i => (Y i).val),hs,hb,bs,
    (fun x => (all _ (bt x)).2.2.2),hl,hg,rank,li,?_⟩
  filter_upwards [eq,he] with x h₁ h₂
  change b x = g x at h₁
  change r (g x) = r z + tangent Y x at h₂
  unfold L
  rw [heq _ (bt x),heq z hz,h₁,h₂,Submodule.coe_add,← add_assoc]
  congr 1
  change (directions X a).subtype (∑ i, x i • Y i) = ∑ i, x i • (Y i).val
  rw [map_sum]
  simp only [map_smul,Submodule.subtype_apply]

end LieMemory
