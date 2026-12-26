import Petz
import Bound
import Boundary
import Rate

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open Filter Topology

abbrev Below := Set.Iio (0:ℝ)
abbrev Middle := Set.Ioo (0:ℝ) 1
abbrev Above := Set.Ioi (1:ℝ)

def xn (t : Below) := renyi leftR leftS (1 - t)
def yn (t : Below) := renyi rightR rightS (1 - t)
def gn (t : Below) := (t:ℝ) / (t - 1:ℝ)
def xm (t : Middle) := petz leftR leftS t
def ym (t : Middle) := petz rightR rightS t
def pm (μ : ℝ) (t : Middle) := (t:ℝ) / (1-t:ℝ) * μ
def xp (t : Above) := renyi leftR leftS t
def yp (t : Above) := renyi rightR rightS t
def gp (t : Above) := (t:ℝ) / (t-1:ℝ)

/-- (179a-c) in the normalized variables for these two pairs. -/
def tradeoffNeg (μ : ℝ) : ℝ :=
  ⨆ j, ⨅ i, QRate.game (fun t => gn t*xn t) (fun t => gn t*yn t)
    (fun t => -(gn t * -μ)) i j

def tradeoffMid (μ : ℝ) : ℝ :=
  ⨅ j, ⨆ i, QRate.game xm ym (pm μ) i j

def tradeoffPos (μ : ℝ) : ℝ :=
  ⨆ j, ⨅ i, QRate.game xp yp (fun t => gp t * μ) i j

def tradeoff (a μ : ℝ) := if μ ≤ -a then tradeoffNeg μ else if μ < 0 then tradeoffMid μ else tradeoffPos μ

theorem neg_paper (t : Below) :
    -paperD leftR leftS t = gn t*xn t ∧ -paperD rightR rightS t = gn t*yn t := by
  have h : (t:ℝ) < 0 := t.2
  have reg : QRate.regular t := ⟨h.ne,by linarith⟩
  rw [paper_eq leftR_valid.1 leftS_valid.1 reg,
      paper_eq rightR_valid.1 rightS_valid.1 reg]
  simp only [QRate.minimalQ,ite_eq_right (by linarith : ¬ (1:ℝ)/2 ≤ (t:ℝ)),gn,xn,yn,
    reverse_left (by linarith : 0 < -((t:ℝ)-1)), reverse_right,and_self,
    show (1-(t:ℝ)) = -(t-1:ℝ) by ring,div_neg,neg_mul,neg_neg]

theorem pos_paper (t : Above) : paperD leftR leftS t = xp t ∧ paperD rightR rightS t = yp t := by
  have h : 1 < (t:ℝ) := t.2
  have reg : QRate.regular t := ⟨by linarith,h.ne'⟩
  rw [paper_eq leftR_valid.1 leftS_valid.1 reg,
      paper_eq rightR_valid.1 rightS_valid.1 reg]
  simp only [QRate.minimalQ,ite_eq_left (by linarith : 1/2 ≤ (t:ℝ)),xp,yp,and_self]

theorem xn_inf {a : ℝ} (ha : Tendsto (renyi leftR leftS) (𝓝[≠] 1) (𝓝 a)) :
    (⨅ i, xn i) ≤ a := by
  have h : BddBelow (Set.range xn) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    have h : (i:ℝ) < 0 := i.2
    have e := all_orders (t:=1-i) (by linarith) (by linarith)
    exact (e.2.trans e.1).le
  have hp : Tendsto (renyi leftR leftS) (𝓝[>] 1) (𝓝 a) :=
    ha.mono_left (nhdsWithin_mono _ (fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx)))
  apply ge_of_tendsto hp
  filter_upwards [self_mem_nhdsWithin] with s hs
  let i : Below := ⟨1-s,Set.mem_Iio.mpr (sub_neg.mpr (Set.mem_Ioi.mp hs))⟩
  have e : xn i = renyi leftR leftS s := by simp only [xn,i,sub_sub_cancel]
  rw [← e]
  exact ciInf_le h i

theorem interval_tradeoff {a lam : ℝ} (ha : Tendsto (renyi leftR leftS) (𝓝[≠] 1) (𝓝 a))
    (hl : 0 ≤ lam) :
    1 ≤ ⨅ μ : Set.Icc (-lam) lam, tradeoff a μ := by
  have : Nonempty Below := ⟨⟨-1,by norm_num⟩⟩
  have : Nonempty Middle := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  have : Nonempty Above := ⟨⟨2,by norm_num⟩⟩
  obtain ⟨d,hd,he⟩ := right_uniform
  refine QRate.interval_lower xn yn gn xm ym pm xp yp gp hl hd ?_ ?_ ?_ ?_
    (xn_inf ha) ?_ ?_ ?_ hd ?_ ?_ ?_
  · intro i
    have h : (i:ℝ) < 0 := i.2
    exact he _ (by linarith)
  · intro i
    have h : (i:ℝ) < 0 := i.2
    exact (all_orders (t:=1-i) (by linarith) (by linarith)).1.le
  · intro i
    have h : (i:ℝ) < 0 := i.2
    exact div_pos_of_neg_of_neg h (by linarith)
  · intro i
    have h : (i:ℝ) < 0 := i.2
    exact (div_le_iff_of_neg (by linarith : (i:ℝ)-1 < 0)).mpr (by linarith)
  · exact fun i => petz_right_pos i.2.1 i.2.2
  · exact fun i => petz_compare i.2.1 i.2.2
  · intro m _ hm
    refine ⟨-Real.log rare,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (div_pos i.2.1 (sub_pos.mpr i.2.2)).le hm.le)).trans (petz_upper i.2.1 i.2.2)
  · exact fun i => he _ i.2
  · intro i
    have h : 1 < (i:ℝ) := i.2
    exact (all_orders (by linarith) h.ne').1.le
  · intro i
    have h : 1 < (i:ℝ) := i.2
    exact (div_pos (by linarith : 0 < (i:ℝ)) (sub_pos.mpr h)).le

end QCert

#print axioms QCert.Below
#print axioms QCert.Middle
#print axioms QCert.Above
#print axioms QCert.xn
#print axioms QCert.yn
#print axioms QCert.gn
#print axioms QCert.xm
#print axioms QCert.ym
#print axioms QCert.pm
#print axioms QCert.xp
#print axioms QCert.yp
#print axioms QCert.gp
#print axioms QCert.tradeoffNeg
#print axioms QCert.tradeoffMid
#print axioms QCert.tradeoffPos
#print axioms QCert.tradeoff
#print axioms QCert.neg_paper
#print axioms QCert.pos_paper
#print axioms QCert.xn_inf
#print axioms QCert.interval_tradeoff
