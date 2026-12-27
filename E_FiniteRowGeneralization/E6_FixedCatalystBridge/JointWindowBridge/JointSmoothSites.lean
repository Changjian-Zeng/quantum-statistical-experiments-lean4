import JointSmoothShift
import JointJumpSmooth

noncomputable section
namespace LieMemory
open Matrix Module Filter Metric Topology MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {d h : ℕ}

theorem smooth_extension (X : Fin h → Space d) (a : Fin h) (ε : ℝ) :
    siteExtension X a (fun P : {Q : PulseData X a // SmoothPulses ε Q} => P.val.K)
      (fun P => openTrace P.val.line) (fun P => continued P.val.line Complex.I)
      (smoothRatios X a ε) := by
  rintro ⟨P,hp⟩ _ _ ⟨⟨Q,hq⟩,rfl⟩
  obtain ⟨c,hc,hd,ht,hv⟩ := window_turn P Q
  let U := continued P.line Complex.I
  have hu : U ∈ unitaryGroup (Fin d) ℂ := (end_unitary P.compact (pulse_line_off P)).1
  let V := fun n => movingBase P (c n)
  have co (n) : ContinuousOn (V n) Q.K := movingBase_continuous P Q (hd n)
  have un (n u) (ho : u ∈ Q.K) : V n u ∈ unitaryGroup (Fin d) ℂ :=
    movingBase_unitary P Q (hd n) u ho
  let R := rotateLine Q.line Q.K (fun _ => U) Q.compact continuousOn_const (fun _ _ => hu)
  let T := fun n => rotateLine Q.line Q.K (V n) Q.compact (co n) (un n)
  have hR (x) (hx : x ∉ Q.K) : R.P x = 1 :=
    rotateLine_off _ _ _ _ _ _ hx
  have hT (n x) (hx : x ∉ Q.K) : (T n).P x = 1 :=
    rotateLine_off _ _ _ _ _ _ hx
  have hr (x) : R.P x = Uᴴ * Q.line.P x * U := by
    by_cases hx : x ∈ Q.K
    · exact rotateLine_on _ _ _ _ _ _ hx
    rw [hR x hx,pulse_line_off Q x hx,Matrix.mul_one]
    exact (mem_unitaryGroup_iff'.mp hu).symm
  have hy : Tendsto (fun n => (T n).lpWeight) atTop (𝓝 R.lpWeight) :=
    rotateLine_tendsto Q.line Q.K V U Q.compact co un hu hv
  let g := fun n => appendShift P Q (c n)
  have off (n x) (hx : x ∉ (g n).K) : x ∉ P.K ∧ x - c n ∉ Q.K := by
    change x ∉ (appendShift P Q (c n)).K at hx
    rw [appendShift_K P Q (hd n)] at hx
    exact ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr ⟨x-c n,h,by dsimp; ring⟩)⟩
  have edges (n) := shift_edges (g n).compact P.compact Q.compact (pulse_line_off (g n))
    (pulse_line_off P) (hT n) (off n) (shift_identity P Q (hd n) (ht n) (T n)
      (fun _ hx => rotateLine_on _ _ _ _ _ _ hx) (hT n))
  refine ⟨fun n => ⟨g n,hp.append_shift hq (hd n)⟩,?_,?_⟩
  · have top := (normalized_top Q.compact hT hR hy hc).const_mul U
    rw [rotated_ratio Q.line R hu hr] at top
    exact top.congr' (Eventually.of_forall (fun n => (edges n).2.symm))
  · intro x hx
    have ev : ∀ᶠ n in atTop, x ∉ (g n).K := by
      filter_upwards [hc.eventually (shift_off Q x)] with n hn
      change x ∉ (appendShift P Q (c n)).K
      rw [appendShift_K P Q (hd n)]
      exact fun h => h.elim hx hn
    have old := (normalized_old Q.compact hT hR hy hc x).const_mul (openTrace P.line x)
    rw [Matrix.mul_one] at old
    exact ⟨ev, old.congr' (ev.mono fun n h => ((edges n).1 x h).symm)⟩


variable [NeZero d]

set_option maxHeartbeats 1400000 in
theorem smooth_pulse_chart (X : Fin h → Space d) (a : Fin h) {ε : ℝ} (he : 0 < ε) :
    let p := finrank ℝ (directions X a)
    ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d),
      SmoothPulses ε P ∧
      (∀ i, tsupport (D i) ⊆ P.Kᶜ) ∧
      Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))) ∧
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
      let L := fun v => anchor (X a) + doubledField (lineField S) (1,v)
      ContDiffAt ℝ 1 L 0 ∧
      (∀ v, L v - anchor (X a) ∈ directions X a) ∧
      ∃ (r : Coordinates p → directions X a) (t : ℝ),
        ContDiffAt ℝ 1 r 0 ∧ 0 < t ∧ t < min ε 1 ∧
        IsOpen (r '' amplitudeBox p t) ∧
        ∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (r u).val ∧
          Function.Surjective (fderiv ℝ r u) ∧ Filter.map r (𝓝 u) = 𝓝 (r u) ∧
          ∃ Q : PulseData X a, SmoothPulses ε Q ∧ Q.Z = pulseLog X a P.Z j D (1,u) ∧
            Q.K = P.K ∪ ⋃ i, tsupport (D i) ∧
            (2:ℂ) • deriv (stripMatrix Q.line.forward) 0 = (r u).val := by
  intro p
  have hh := directions_hermitian X a
  have cl := directions_closed X a
  let _ : Nonempty {Q : PulseData X a // SmoothPulses ε Q} := ⟨⟨_,smooth_empty X a ε⟩⟩
  obtain ⟨R,j,y,D,_,_,out,dj,chart⟩ := positive_boundary_sites
    (X := X) (F := {Q : PulseData X a // SmoothPulses ε Q})
    (K := fun P => P.val.K) (B := fun P => openTrace P.val.line)
    (U := fun P => continued P.val.line Complex.I) a (fun P => P.val.compact)
    (fun P => openTrace_continuous P.val.compact (pulse_line_off P.val))
    (fun P => openTrace_top P.val.compact (pulse_line_off P.val))
    (fun P _ hu => mem_unitaryGroup_iff'.mp (openTrace_unitary P.val.compact (pulse_line_off P.val) hu))
    (fun P => openTrace_action P.val.compact (pulse_line_off P.val) hh cl
      (log_weight_in P.val.mem P.val.line_eq))
    (smooth_extension X a ε) (smooth_pulse_jump X a he) rightDensity_pos rightDensity_continuous
  let P := R.val
  have hp : SmoothPulses ε P := R.property
  obtain ⟨M,hM⟩ := P.bounded
  have hm := pulseLog_measurable X a P.Z j D P.measurable
  have hb := pulseLog_bounded X a P.Z j D hM
  obtain ⟨S,hS,_⟩ := density_family (pulseLog X a P.Z j D) hm
    (pulseLog_hermitian X a P.Z j D P.hermitian) hb
  have oh : ∀ i u, u ∈ tsupport (D i) → P.Z u = 0 :=
    fun i u h => P.outside u (out i h)
  have hv := openTrace_ae P.compact (pulse_line_off P)
  obtain ⟨reg,axes⟩ := actual_axes X a P.Z j D P.measurable hM oh P.line P.line_eq
    (openTrace P.line) (hv.mono fun _ hu ⟨i,hi⟩ => hu (out i hi)) S hS
  have mem (v : Coordinates p) :
      anchor (X a) + doubledField (lineField S) (1,v) - anchor (X a) ∈ directions X a := by
    rw [add_sub_cancel_left]
    exact log_response_mem (pulseLog X a P.Z j D) hm hb hS hh cl
      (pulseLog_mem X a P.Z j D P.mem) _
  refine ⟨P,j,y,D,S,hp,out,dj,hS,reg,mem,?_⟩
  obtain ⟨r,t,cr,ht,lt,op,all⟩ := chart _ reg mem axes ε he
  refine ⟨r,t,cr,ht,lt,op,?_⟩
  intro u hu
  obtain ⟨e,b,m⟩ := all u hu
  obtain ⟨Q,hq,hk⟩ := legal_box P j D out dj (lt_min_iff.mp lt).2 hu
  refine ⟨e,b,m,Q,hp.add_box j D out dj lt hu hq hk,hq,hk,?_⟩
  have same : Q.line.P = (S (1,u)).P := by
    funext z
    rw [Q.line_eq,hq,hS]
  have hg : stripMatrix Q.line.forward = lineField S (1,u) := by
    funext z
    exact disk_congr (line_forward_agreement _ _ same) _
  rw [hg]
  exact add_left_cancel e


theorem smooth_full_sites (X : Fin h → Space d) (a : Fin h) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set (directions X a), IsOpen U ∧ U.Nonempty ∧
      ∀ w ∈ U, ∃ P : PulseData X a, SmoothPulses ε P ∧
        (2:ℂ) • deriv (stripMatrix P.line.forward) 0 = w.val := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r,t,_,ht,_,op,all⟩ := smooth_pulse_chart X a he
  refine ⟨_,op,(amplitude_nonempty ht).image r,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨_,_,_,P,hp,_,_,e⟩ := all u hu
  exact ⟨P,hp,e⟩

end LieMemory
