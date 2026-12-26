import QuantumCommon.ArcPath
import QuantumCommon.ArcTransport
import QuantumCommon.ArcHarmonic
import QuantumCommon.ArcSlack

/-! The two traces bounding a path are specified to second order.
The polynomials may depend on the radius but never on the point of the circle. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

variable {V : Fin 3 → Sq ι} {H C F J D S T : Sq ι} {g : ℝ → ℂ → Sq ι}

def ArcScores (V : Fin 3 → Sq ι) (a b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (L U : Sq ι) (f : ℂ → Sq ι),
    ArcBand f L U ∧ L.trace.re = 1+t*a+t^2*(b-δ) ∧ U.trace.re = 1+t*a+t^2*(b+δ) ∧
    (∀ z (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (hz : ‖z‖ = 1),
      IndexPath V 0 (arcList t z ht hz) (f z))

theorem arcBand_slack (hh : H.IsHermitian) (hc : C.IsHermitian)
    (hf : ∀ t z, (g t z).IsHermitian) (he : ArcError g H C F J D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ArcBand (g t)
      (indexDegree_series t H (C - Dᴴ * D - (δ:ℂ) • 1))
      (indexDegree_series t H (C - Dᴴ * D + (δ:ℂ) • 1)) :=
  arcSlack H C F J D hh hc δ hδ g hf he

theorem arcScores_of_chain (hr : R.trace = 1) (hs : S * Sᴴ = R)
    (h : S * T = 1) (h' : T * S = 1)
    (hh : H.IsHermitian) (hc : C.IsHermitian)
    (hf : ∀ t z, (g t z).IsHermitian) (he : ArcError g H C F J D)
    (hp : ArcChain V S g) :
    ArcScores V (R*H).trace.re (R*(C-Dᴴ*D)).trace.re := by
  intro δ hδ
  filter_upwards [arcBand_slack hh hc hf he hδ] with t ht
  refine ⟨_,_,_,arcBand_transport h h' ht,?_,?_,hp t⟩
  · rw [arcBand_trace,hs,indexDegree_series_trace,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul,hr,mul_one,Complex.sub_re,
      Complex.ofReal_re,Complex.one_re]
  · rw [arcBand_trace,hs,indexDegree_series_trace,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_one,trace_add,trace_smul,smul_eq_mul,hr,mul_one,Complex.add_re,
      Complex.ofReal_re,Complex.one_re]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {W : Fin 3 → Sq κ}

theorem arcScores_joint {a b c d : ℝ} (ha : ArcScores V a b) (hb : ArcScores W c d)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (L : Sq ι) (U : Sq κ)
      (P : ι → ι → Polynomial ℂ) (Q : κ → κ → Polynomial ℂ),
      IndexCircle V W L U P Q ∧ L.trace.re = 1+t*a+t^2*(b-δ) ∧
        U.trace.re = 1+t*c+t^2*(d+δ) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Icc (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t ht h
    exact ⟨le_of_lt ht,h⟩
  filter_upwards [ha δ hd,hb δ hd,he] with t hx hy ht
  obtain ⟨L,_,f,⟨hl,_,P,_,hp,_,h⟩,el,_,hf⟩ := hx
  obtain ⟨_,U,k,⟨_,hu,_,Q,_,hq,u⟩,_,eu,hk⟩ := hy
  exact ⟨L,U,P,Q,⟨hl,hu,hp,hq,fun z hz => ⟨0,_,f z,k z,hf z ht hz,hk z ht hz,
    (h z hz).1,(u z hz).2⟩⟩,el,eu⟩

theorem arcScores_strict {a b d : ℝ} (ha : ArcScores V a b) (hb : ArcScores W a d)
    (h : d < b) :
    ∃ (L : Sq ι) (U : Sq κ) (P : ι → ι → Polynomial ℂ) (Q : κ → κ → Polynomial ℂ),
      IndexCircle V W L U P Q ∧ U.trace.re < L.trace.re := by
  let δ := (b-d)/4
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨t,ht,⟨L,U,P,Q,hc,el,eu⟩⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (arcScores_joint ha hb hd)).exists
  refine ⟨L,U,P,Q,hc,?_⟩
  rw [el,eu]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (by unfold δ; linarith) (pow_pos ht 2)) _

end QuantumCommon
