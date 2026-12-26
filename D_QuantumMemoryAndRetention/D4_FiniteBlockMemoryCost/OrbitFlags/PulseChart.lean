import RelativeChart
import PulseBumps

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory Module Metric Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {d h p : ℕ} {X : Fin h → Space d}

theorem weighted_sites {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Fin p → ℝ → F} {x : Fin p → ℝ}
    {w : ℝ → ℝ} (hw : ∀ u, 0 < w u)
    (h : LinearIndependent ℝ (fun i => E i (x i))) :
    LinearIndependent ℝ (fun i => w (x i) • E i (x i)) :=
  h.smul_of_isRightRegular (w := fun i => w (x i)) fun _ =>
    fun _ _ e => mul_right_cancel₀ (hw _).ne' e

theorem pulse_chart (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    (dim : p = finrank ℝ (directions X a))
    {E : Fin p → ℝ → directions X a} {Ω : Set ℝ} {x : Fin p → ℝ}
    (op : IsOpen Ω) (hx : ∀ i, x i ∈ Ω) (he : ∀ i, Continuous (E i))
    (li : LinearIndependent ℝ (fun i => E i (x i)))
    {w : ℝ → ℝ} (hw : ∀ u, 0 < w u) (cw : Continuous w) :
    ∃ (y : Fin p → ℝ) (B : ∀ i, ContDiffBump (y i)), (∀ i, tsupport (B i) ⊆ Ω) ∧
      Pairwise (fun i j => Disjoint (tsupport (B i)) (tsupport (B j))) ∧
      ∀ (L : Coordinates p → Space d) (G : Fin p → Coordinates p → ℝ → directions X a),
        (∀ i, Continuous (G i).uncurry) → (∀ i, G i 0 = E i) →
        L 0 - anchor (X a) ∈ directions X a →
        (∀ᶠ v in 𝓝 (0:Coordinates p), HasFDerivAt L
          ((directions X a).subtypeL.comp (tangent (impulse B w G v))) v) →
        ∀ ε : ℝ, 0 < ε → ∃ (f : Coordinates p → directions X a) (t : ℝ),
          ContDiffAt ℝ 1 f 0 ∧ 0 < t ∧ t < min ε 1 ∧
          IsOpen (f '' amplitudeBox p t) ∧
          (∀ u ∈ amplitudeBox p t, L u = anchor (X a) + (f u).val ∧
            Function.Surjective (fderiv ℝ f u) ∧ Filter.map f (𝓝 u) = 𝓝 (f u)) ∧
          ∃ z ∈ amplitudeBox p t, ∃ δ > 0, closedBall z δ ⊆ amplitudeBox p t ∧
            IsFaithfulState (gibbs (L z)) ∧ degree (directions X a) (L z) = 2 * exponent X a ∧
            degree (directions X a) (gibbs (L z)) = 2 * exponent X a ∧
            ∃ v : Fin (2 * exponent X a) → Coordinates p,
              LinearIndependent ℝ (fun i =>
                action (fderiv ℝ f z (v i)).val (gibbs (L z))) := by
  obtain ⟨y,B,s,dj,q⟩ := pulse_bumps (E := fun i u => w u • E i u) op hx
    (fun i => cw.smul (he i)) (weighted_sites hw li)
  refine ⟨y,B,s,dj,?_⟩
  intro L G hg init g dv ε hε
  obtain ⟨f,der,eq⟩ := relative_chart (D := fun v => tangent (impulse B w G v)) g dv
  obtain ⟨c,b⟩ := impulse_derivative B cw hg der
  have rank : LinearIndependent ℝ (impulse B w G 0) := by
    change LinearIndependent ℝ (fun i => ∫ u, B i u • (w u • G i 0 u))
    simp only [init]
    exact q
  have full := rank.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin _).trans dim)
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp eq
  obtain ⟨t,ht,lt,o,all,z,hz,δ,hδ,cc,k⟩ := positive_rank hf a c b full
    (show 0 < min r ε by positivity)
  have l : t < min ε 1 := lt_min ((lt_min_iff.mp (lt_min_iff.mp lt).1).2)
    (lt_min_iff.mp lt).2
  have inside (u) (hu : u ∈ amplitudeBox p t) : L u = anchor (X a) + (f u).val := by
    apply m
    rw [mem_ball_zero_iff,pi_norm_lt_iff hr]
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (hu i).1]
    exact (hu i).2.trans (lt_min_iff.mp (lt_min_iff.mp lt).1).1
  refine ⟨f,t,c,ht,l,o,fun u hu => ⟨inside u hu,all u hu⟩,z,hz,δ,hδ,cc,?_⟩
  rw [inside z hz]
  exact k

end LieMemory
