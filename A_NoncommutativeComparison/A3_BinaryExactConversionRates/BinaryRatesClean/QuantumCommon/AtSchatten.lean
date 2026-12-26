import QuantumCommon.AtMomentBand
import QuantumCommon.AtAngleTop
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}

def atSchattenCost (M : Sq I) (s : ℝ) :=
  if s=0 then -2*log (atTopRoot M) else -2*s*log (atMoment M s)

def atG (Z : Fin 2 → Sq I) (u v : ℝ) :=
  atSchattenCost (atKernel Z u v) ((u+v)/2)

theorem atSchatten_band {M : Sq I} {s : ℝ}
    (hm : M ≠ 0) (hs : s ∈ Set.Icc (0:ℝ) 1) : AtEnvelope M s (atSchattenCost M s) := by
  unfold atSchattenCost
  split
  · rename_i he
    subst s
    apply atMoment_band hm
    intro n D fi ne v E h
    obtain ⟨i,hi,hp,hl⟩ := atAngle_top hm h
    exact atSing_zero hp i hi hl h.pos _
  · rename_i he
    exact atMoment_positive hm (lt_of_le_of_ne hs.1 (Ne.symm he)) hs.2

theorem AtRead.schatten (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    X u v = atG Z u v := by
  have hs : (u+v)/2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have e := hx.envelope hZ hu hv
  have k := atSchatten_band e.ne hs
  exact le_antisymm (k.le e hs) (e.le k hs)

theorem atG_read (hZ : ∀ i, IsQuantumState (Z i)) (hz : Z 0*Z 1 ≠ 0) : AtRead Z (atG Z) := by
  have hx := atValue_read hZ hz
  intro n hn
  obtain ⟨D,fi,ne,s,P,E,a,c,h,hc,hb⟩ := hx n hn
  refine ⟨D,fi,ne,s,P,E,a,c,h,hc,fun u v hu hv => ?_⟩
  rw [← hx.schatten hZ hu hv]
  exact hb u v hu hv

end QuantumCommon
