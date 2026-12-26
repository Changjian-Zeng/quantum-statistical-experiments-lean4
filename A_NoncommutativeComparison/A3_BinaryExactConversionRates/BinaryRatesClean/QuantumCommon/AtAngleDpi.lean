import QuantumCommon.AtAngleWitness
import QuantumCommon.AtForwardTest
import QuantumCommon.AtReturnMonotone
import QuantumCommon.AtReturnLimit
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

open Real
variable {I O D J : Type} [Fintype I] [Fintype O] [Fintype D] [Fintype J]
  [DecidableEq I] [DecidableEq O] {Z s : Fin 2 → Sq I} {Y w : Fin 2 → Sq O}
  {P : Fin 2 → D → Sq I} {Q : Fin 2 → J → Sq O} {E : D → Sq I} {F : J → Sq O}
  {a : Fin 2 → D → ℝ} {b : Fin 2 → J → ℝ} {c : D → ℝ} {d : J → ℝ}
  {X T : ℝ → ℝ → ℝ}

/-- The tag chosen in the target may depend on the point of the square. -/
theorem atAngle_dpi_tag [Nonempty J] (he : Exact Z Y) (h : AtAngleTags Z s P E a c)
    (k : AtAngleTags Y w Q F b d)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (g : D) :
    ∃ j, atScore ((F j).trace.re*b 0 j) ((F j).trace.re*b 1 j) (d j) u v ≤
      atScore ((E g).trace.re*a 0 g) ((E g).trace.re*a 1 g) (c g) u v +
        2*log (Fintype.card J) := by
  obtain ⟨H,hH,U,hs,hb,ht⟩ := h.witness he g
  have h₀ := mul_pos (h.ha g).trace_pos (h.hpos 0 g)
  have h₁ := mul_pos (h.ha g).trace_pos (h.hpos 1 g)
  have hd := atForward_test (hs 0) (hs 1) h₀ h₁ (hb 0) (hb 1) k
  rw [ht,Complex.norm_real,Real.norm_of_nonneg (h.ha g).pos.le] at hd
  exact atReturn_mono_score h₀ h₁ (h.ha g).pos
    (fun j => mul_pos (k.ha j).trace_pos (k.hpos 0 j))
    (fun j => mul_pos (k.ha j).trace_pos (k.hpos 1 j))
    (fun j => (k.ha j).pos) hu hv hd

/-- Physical postprocessing cannot increase the limiting score, including
all four edges and corners. The experiment remains fixed at every length. -/
theorem atAngle_dpi (he : Exact Z Y) (hx : AtRead Z X) (ht : AtRead Y T)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    T u v ≤ X u v := by
  apply atReturn_limit 1 1 (Fintype.card I) (Fintype.card O) _ _ 0
  intro N
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨D,hD,nd,s,P,E,a,c,h,hK,h₁⟩ := hx n hn
  obtain ⟨J,hJ,nj,w,Q,F,b,d,k,hB,h₂⟩ := ht n hn
  obtain ⟨g,hg⟩ := (h₁ u v hu hv).2
  have hn' : Exact (fcBlock Z n) (fcBlock Y n) := exact_power he n
  obtain ⟨j,hj⟩ := atAngle_dpi_tag hn' h k hu hv g
  have hlow := (h₂ u v hu hv).1 j
  refine ⟨n,1,Fintype.card D,Fintype.card J,Nat.le_succ _,hn,one_pos,
    Fintype.card_pos,Fintype.card_pos,?_,?_,?_⟩
  · simpa only [mul_one] using hK
  · simpa only [mul_one] using hB
  · rw [mul_one,mul_zero,add_zero]
    exact hlow.trans (hj.trans (add_le_add hg le_rfl))

end QuantumCommon
