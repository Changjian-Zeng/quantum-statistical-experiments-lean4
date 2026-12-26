import PulseSupply

set_option maxHeartbeats 1600000

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory
open scoped Matrix.Norms.L2Operator
variable {d h p k : ℕ} {X : Fin h → Space d}

set_option maxHeartbeats 900000 in
theorem mass_active_slice (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let p := finrank ℝ (directions X a)
    let k := 2 * exponent X a
    ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
        (S : ℝ × Coordinates p → LineData d) (b : Coordinates k → Coordinates p)
        (L : Space d) (Y : Fin k → Space d),
      (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
      Continuous b ∧ ContDiffAt ℝ 2 b 0 ∧
      (∀ i, tsupport (D i) ⊆ P.Kᶜ) ∧
      Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))) ∧
      (∃ t : ℝ, t < 1 ∧ ∀ x, b x ∈ amplitudeBox p t) ∧
      L.IsHermitian ∧ IsFaithfulState (gibbs L) ∧
      degree (directions X a) (gibbs L) = k ∧
      LinearIndependent ℝ (fun i => action (Y i) (gibbs L)) ∧
      ∀ᶠ x in 𝓝 0, anchor (X a) + doubledField (lineField S) (1,b x) = L + tangent Y x := by
  intro p k
  obtain ⟨P,j,y,D,S,_,out,dj,hs,_,_,ch⟩ := full_sites hf a
  obtain ⟨r,t,_,_,lt,_,all,z,hz,_,_,_,hg,_,rank,_⟩ := ch 1 zero_lt_one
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
    out,dj,⟨t,(lt_min_iff.mp lt).2,bt⟩,hl,hg,rank,li,?_⟩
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
end

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker
variable {d h e : ℕ} {X : Fin h → Space d}

section
open scoped Matrix.Norms.L2Operator

def TracePulseSystem (X : Fin h → Space d) (a : Fin h) (e : ℕ)
    (F : Coordinates (2*e) → ℂ → Space d) : Prop :=
  let p := finrank ℝ (directions X a)
  ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
      (S : ℝ × Coordinates p → LineData d) (b : Coordinates (2*e) → Coordinates p),
    (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
    Continuous b ∧ ContDiffAt ℝ 2 b 0 ∧
    (∀ i, tsupport (D i) ⊆ P.Kᶜ) ∧
    Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))) ∧
    (∃ t : ℝ, t < 1 ∧ ∀ x, b x ∈ amplitudeBox p t) ∧
    F = anchorField (anchor (X a)) (fun x => S (1,b x))

set_option maxHeartbeats 1200000 in
theorem mass_system_geometry (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let e := exponent X a
    ∃ (F : Coordinates (2*e) → ℂ → Space d) (L : Space d) (Y : Fin (2*e) → Space d),
      TracePulseSystem X a e F ∧ normalizedField F ∧ L.IsHermitian ∧
      IsFaithfulState (gibbs L) ∧ degree (directions X a) (gibbs L) = 2*e ∧
      (∀ x (t : ℝ), F x (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ) ∧
      Continuous (boundaryMotion F).uncurry ∧
      (∀ᶠ x in 𝓝 0, doubledField F x = L + tangent Y x) ∧
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ axialSeparation F (gibbs L) δ c := by
  intro e
  obtain ⟨P,j,y,D,S,b,L,Y,hs,hb,bs,out,dj,legal,hl,hg,rank,li,he⟩ := mass_active_slice hf a
  let H := anchor (X a)
  let f := fun x : Coordinates (2*e) => ((1:ℝ),b x)
  let T := fun x => S (f x)
  let F := anchorField H T
  have hh : H.IsHermitian := cfc_predicate Real.log _
  have ax := axis_smooth (pulseLog X a P.Z j D)
    (pulseLog_measurable X a P.Z j D P.measurable)
    (pulseLog_bounded X a P.Z j D P.bounded.choose_spec) hs
  have hu := anchor_unitary hh T
  have norm : normalizedField F := anchor_normalized H T
  have cf : Continuous f := continuous_const.prodMk hb
  have con : Continuous (boundaryMotion F).uncurry := by
    have ct : Continuous (turn H) :=
      continuous_iff_continuousAt.mpr fun t =>
        (NormedSpace.exp_analytic (𝕂 := ℝ) _).continuousAt.comp
          (f := fun u : ℝ => u • (Complex.I • ((1/2:ℝ) • H)))
          (continuousAt_id.smul continuousAt_const)
    have ca : Continuous (fun w : ℝ × (ℝ × Coordinates (finrank ℝ (directions X a))) =>
        lineField S w.2 (Complex.I*w.1)) :=
      continuous_iff_continuousAt.mpr fun w => (ax w.1 w.2).continuousAt
    have ht := (ct.comp continuous_fst).mul
      (ca.comp (continuous_fst.prodMk (cf.comp continuous_snd)))
    exact ht.congr fun w => (anchor_axial H T w.2 w.1).symm
  have sm : ContDiffAt ℝ 2 (fun w : ℝ × Coordinates (2*e) => F w.2 (Complex.I*w.1)) (0,0) := by
    apply anchor_smooth H T
    have sf : ContDiffAt ℝ 2 f 0 := contDiffAt_const.prodMk bs
    have st : ContDiffAt ℝ 2 (fun y : ℝ × Coordinates (2*e) => (y.1,f y.2)) (0,0) :=
      contDiffAt_fst.prodMk (sf.comp (0,0) (f := Prod.snd) contDiffAt_snd)
    exact (ax 0 (f 0)).comp (0,0) (f := fun y : ℝ × Coordinates (2*e) => (y.1,f y.2)) st
  have herm (x) : (doubledField F x).IsHermitian := by
    unfold F
    rw [anchor_double]
    exact hh.add (line_hermitian T x)
  have aff : ∀ᶠ x in 𝓝 0, doubledField F x = L + tangent Y x := by
    filter_upwards [he] with x hx
    unfold F
    rw [anchor_double]
    exact hx
  exact ⟨F,L,Y,⟨P,j,y,D,S,b,hs,hb,bs,out,dj,legal,rfl⟩,norm,hl,hg,rank,hu,con,aff,
    axial_separation norm herm sm li aff⟩

end

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 950000 in
theorem mass_prepared_system (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let e := exponent X a
    ∃ (F : Coordinates (2*e) → ℂ → Space d) (L : Space d) (δ R : ℝ),
      TracePulseSystem X a e F ∧ normalizedField F ∧ IsFaithfulState (gibbs L) ∧
      degree (directions X a) (gibbs L) = 2*e ∧ 0 < δ ∧ 0 < R ∧
      Integrable (doubledField F) (centeredLaw (2*e) δ) ∧
      cfc Real.log (gibbs L) =
        (∫ x, doubledField F x ∂centeredLaw (2*e) δ) + logOffset L • (1 : Space d) ∧
      ∀ n m : ℕ, 0 < m →
        TraceStripSupply X (gibbs L) e F (centeredLaw (2*e) δ) n m →
        TraceWitnessSupply X (gibbs L) e R n m := by
  intro e
  obtain ⟨F,L,Y,legal,hs,hl,hg,rank,unit,con,aff,δ,c,hd,hc,sep⟩ := mass_system_geometry hf a
  obtain ⟨ε,hε,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp aff
  obtain ⟨r,hr,le,u,N,A,D,q,pos,choose⟩ := axis_sample (e := e) F hg unit con
    (logOffset L) hd hc sep hε
  obtain ⟨prob,hb,_,symm⟩ := centered_law (2*e) hr
  have hd' : d ≠ 0 := by
    intro h
    subst d
    have h' := (hf a).2
    simp [Matrix.trace] at h'
  let _ : NeZero d := ⟨hd'⟩
  let _ := prob
  have ha : ∀ᵐ x ∂centeredLaw (2*e) r, doubledField F x = L + tangent Y x :=
    hb.mono fun _ hx => ball (closedBall_subset_closedBall le hx)
  obtain ⟨hi,hm⟩ := affine_mean hb symm hl (tangent Y) F ha
  refine ⟨F,L,r,_,legal,hs,hg,rank,hr,pos,hi,hm,?_⟩
  intro n m hp supply
  obtain ⟨J,sc,param,ht,time,delay⟩ := choose n m hp
  exact mass_sample_witness hs hi hm sc param ht time delay supply

theorem mass_faithful_strip (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let e := exponent X a
    ∃ (F : Coordinates (2*e) → ℂ → Space d) (L : Space d) (δ : ℝ),
      TracePulseSystem X a e F ∧ normalizedField F ∧ IsFaithfulState (gibbs L) ∧
      degree (directions X a) (gibbs L) = 2*e ∧ 0 < δ ∧
      ∀ aux : Bool, (0 < e → ∀ n m : ℕ, 0 < m → m ≤ n →
        1 < (m:ℝ) / (((n-m:ℕ):ℝ)+1)^3 →
        TraceStripSupply X (gibbs L) e F (centeredLaw (2*e) δ) n m) → Uniform X aux e := by
  intro e
  obtain ⟨F,L,δ,R,legal,hs,hg,rank,hd,hr,_,_,make⟩ := mass_prepared_system hf a
  refine ⟨F,L,δ,legal,hs,hg,rank,hd,?_⟩
  intro aux test
  apply mass_faithful_uniform aux hf a hg hr
  exact fun hp n m hm le h => make n m hm (test hp n m hm le h)

end LieMemory
end
