import QuantumCommon.ArcScores
import QuantumCommon.ArcTaylor

/-! The moment pair for an experiment and its reflection uses one real Taylor expansion. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

variable {V : Fin 3 → Sq ι}

def ArcSmooth (A B : Sq ι) : Prop :=
  ∃ f : ℝ × ℝ → Sq ι, ContDiffAt ℝ 2 f 0 ∧
    (∀ s : ℝ, f (s,0) = mpow A s) ∧ (∀ s : ℝ, f (0,s) = mpow B s) ∧
    (∀ x, (f x).IsHermitian) ∧ (∀ x, HasMean (mpow A x.1) B x.2 (f x))

def arcMode (V : Fin 3 → Sq ι) :=
  indexDegree_mode (mlog (indexRelative (V 0) (V 1))) (mlog (indexRelative (V 0) (V 2)))

theorem arcData (hv : ∀ i, State (V i))
    (hm : ArcSmooth (indexRelative (V 0) (V 1)) (indexRelative (V 0) (V 2))) :
    ∃ (H C F J : Sq ι) (g : ℝ → ℂ → Sq ι),
      H.IsHermitian ∧ C.IsHermitian ∧ (∀ t z, (g t z).IsHermitian) ∧
      ArcError g H C F J (arcMode V) ∧ ArcChain V (mpow (V 0) (1/2)) g := by
  obtain ⟨f,hf,hx,hy,hh,hp⟩ := hm
  have ha := indexRelative_pos (hv 0).1 (hv 1).1
  have hb := indexRelative_pos (hv 0).1 (hv 2).1
  have h0 : f 0 = 1 := (hx 0).trans (frame_mpow_zero ha)
  have gx := arcAxis ha
  have gy := arcAxis hb
  simp only [← hx] at gx
  simp only [← hy] at gy
  obtain ⟨S,T,U,hs,ht,hu,he⟩ := arcTaylor hf h0 gx gy (Eventually.of_forall hh)
  obtain ⟨C,F,J,hc,hj⟩ := arcMode_peano (a := f) (arcLog_hermitian ha)
    (arcLog_hermitian hb) hs ht hu he
  exact ⟨_,C,F,J,_,(arcLog_hermitian ha).add (arcLog_hermitian hb),hc,
    fun t z => hh (arcShift t z),hj,arcChain (hv 0).1 (hv 1).1 hp⟩

theorem arcPaired (hv : ∀ i, State (V i))
    (hm : ArcSmooth (indexRelative (V 0) (V 1)) (indexRelative (V 0) (V 2))) :
    ∃ (a : ℝ) (C : Sq ι),
      ArcScores V a ((V 0)*(C-(arcMode V)ᴴ*(arcMode V))).trace.re ∧
      ArcScores (fun i => (V i)ᵀ) a
        ((V 0)ᵀ*(Cᵀ-(arcMode V)ᵀᴴ*(arcMode V)ᵀ)).trace.re := by
  obtain ⟨H,C,F,J,g,hh,hc,hg,he,hp⟩ := arcData hv hm
  have hr := (hv 0).1
  have hs := (mpow_posDef hr (1/2)).1
  obtain ⟨e,h,k,_⟩ := mean_sqrt_products hr
  have es : mpow (V 0) (1/2) * (mpow (V 0) (1/2))ᴴ = V 0 := by rw [hs.eq,e]
  refine ⟨_,C,arcScores_of_chain (hv 0).2 es h k hh hc hg he hp,?_⟩
  have es' : (mpow (V 0) (1/2))ᵀ * (mpow (V 0) (1/2))ᵀᴴ = (V 0)ᵀ := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,hs.eq,← transpose_mul,e]
  have h' : (mpow (V 0) (1/2))ᵀ * (mpow (V 0) (-1/2))ᵀ = 1 := by
    rw [← transpose_mul,k,transpose_one]
  have k' : (mpow (V 0) (-1/2))ᵀ * (mpow (V 0) (1/2))ᵀ = 1 := by
    rw [← transpose_mul,h,transpose_one]
  have hr' : (V 0)ᵀ.trace = 1 := by rw [trace_transpose,(hv 0).2]
  have v := arcScores_of_chain hr' es' h' k' hh.transpose hc.transpose
    (fun t z => (hg t z).transpose) (arcMode_flip he) (arcChain_flip hs hp)
  rw [← transpose_mul,trace_transpose,trace_mul_comm H (V 0)] at v
  exact v

end QuantumCommon
