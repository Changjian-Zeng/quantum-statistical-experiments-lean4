import ActiveSlice
import AxisSmooth
import AnchorField
import Separated
import AffineMean
import AxisSample
import SampleWitness

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter Module Metric Topology BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker
variable {d h e : ℕ} {X : Fin h → Space d}

section
open scoped Matrix.Norms.L2Operator

def PulseSystem (X : Fin h → Space d) (a : Fin h) (e : ℕ)
    (F : Coordinates (2*e) → ℂ → Space d) : Prop :=
  let p := finrank ℝ (directions X a)
  ∃ (P : PulseData X a) (j : Fin p → Fin h) (y : Fin p → ℝ) (D : ∀ i, ContDiffBump (y i))
      (S : ℝ × Coordinates p → LineData d) (b : Coordinates (2*e) → Coordinates p),
    (∀ z u, (S z).P u = NormedSpace.exp (pulseLog X a P.Z j D z u)) ∧
    Continuous b ∧ ContDiffAt ℝ 2 b 0 ∧
    (∀ x, ∃ Q : PulseData X a, Q.Z = pulseLog X a P.Z j D (1,b x) ∧
      Q.K = P.K ∪ ⋃ i, tsupport (D i)) ∧
    F = anchorField (anchor (X a)) (fun x => S (1,b x))

set_option maxHeartbeats 1200000 in
theorem system_geometry (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let e := exponent X a
    ∃ (F : Coordinates (2*e) → ℂ → Space d) (L : Space d) (Y : Fin (2*e) → Space d),
      PulseSystem X a e F ∧ normalizedField F ∧ L.IsHermitian ∧
      IsFaithfulState (gibbs L) ∧ degree (directions X a) (gibbs L) = 2*e ∧
      (∀ x (t : ℝ), F x (Complex.I*t) ∈ unitaryGroup (Fin d) ℂ) ∧
      Continuous (boundaryMotion F).uncurry ∧
      (∀ᶠ x in 𝓝 0, doubledField F x = L + tangent Y x) ∧
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ axialSeparation F (gibbs L) δ c := by
  intro e
  obtain ⟨P,j,y,D,S,b,L,Y,hs,hb,bs,legal,hl,hg,rank,li,he⟩ := active_slice hf a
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
  exact ⟨F,L,Y,⟨P,j,y,D,S,b,hs,hb,bs,legal,rfl⟩,norm,hl,hg,rank,hu,con,aff,
    axial_separation norm herm sm li aff⟩

end

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 950000 in
theorem prepared_system (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let e := exponent X a
    ∃ (F : Coordinates (2*e) → ℂ → Space d) (L : Space d) (δ R : ℝ),
      PulseSystem X a e F ∧ normalizedField F ∧ IsFaithfulState (gibbs L) ∧
      degree (directions X a) (gibbs L) = 2*e ∧ 0 < δ ∧ 0 < R ∧
      Integrable (doubledField F) (centeredLaw (2*e) δ) ∧
      cfc Real.log (gibbs L) =
        (∫ x, doubledField F x ∂centeredLaw (2*e) δ) + logOffset L • (1 : Space d) ∧
      ∀ n m : ℕ, 0 < m →
        StripSupply X (gibbs L) e F (centeredLaw (2*e) δ) n m →
        WitnessSupply X (gibbs L) e R n m := by
  intro e
  obtain ⟨F,L,Y,legal,hs,hl,hg,rank,unit,con,aff,δ,c,hd,hc,sep⟩ := system_geometry hf a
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
  exact sample_witness hs hi hm sc param ht time delay supply

theorem faithful_strip (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h) :
    let e := exponent X a
    ∃ (F : Coordinates (2*e) → ℂ → Space d) (L : Space d) (δ : ℝ),
      PulseSystem X a e F ∧ normalizedField F ∧ IsFaithfulState (gibbs L) ∧
      degree (directions X a) (gibbs L) = 2*e ∧ 0 < δ ∧
      ∀ aux : Bool, (0 < e → ∀ n m : ℕ, 0 < m → m ≤ n →
        1 < (m:ℝ) / (((n-m:ℕ):ℝ)+1)^3 →
        StripSupply X (gibbs L) e F (centeredLaw (2*e) δ) n m) → Uniform X aux e := by
  intro e
  obtain ⟨F,L,δ,R,legal,hs,hg,rank,hd,hr,_,_,make⟩ := prepared_system hf a
  refine ⟨F,L,δ,legal,hs,hg,rank,hd,?_⟩
  intro aux test
  apply faithful_uniform aux hf a hg hr
  exact fun hp n m hm le h => make n m hm (test hp n m hm le h)

end LieMemory
