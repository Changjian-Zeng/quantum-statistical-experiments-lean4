import SpliceProbe

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}

open Topology Filter

variable {p q : ℝ}

def readout (E : Matrix I I ℂ) (u v : ℝ) := u • E + v • (1-E)

theorem readout_pos {u v : ℝ} (h : 0 ≤ E) (k : E ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ readout E u v :=
  add_nonneg (smul_nonneg hu h) (smul_nonneg hv (sub_nonneg.mpr k))

theorem readout_cap {u v M : ℝ} (h : 0 ≤ E) (k : E ≤ 1)
    (hu : u ≤ M) (hv : v ≤ M) : readout E u v ≤ M • (1 : Matrix I I ℂ) := by
  calc
    _ ≤ M • E + M • (1-E) :=
      add_le_add (smul_le_smul_of_nonneg_right hu h)
        (smul_le_smul_of_nonneg_right hv (sub_nonneg.mpr k))
    _ = _ := by rw [← smul_add,add_sub_cancel]

theorem readout_trace (tx : X.trace = 1) (he : (X*E).trace = p) (u v : ℝ) :
    (X * readout E u v).trace = ((u*p+v*(1-p) : ℝ) : ℂ) := by
  rw [readout,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,
    trace_smul,trace_smul,Matrix.mul_sub,Matrix.mul_one,trace_sub,tx,he]
  simp [Complex.real_smul]

theorem readout_near (pr : Probe X Y E p q) (tx : X.trace = 1) (ty : Y.trace = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, |x-1| < ε → |y-1| < ε →
      ∃ H : Matrix I I ℂ, 0 ≤ H ∧ H ≤ (2:ℝ) • (1 : Matrix I I ℂ) ∧
        (X*H).trace = x ∧ (Y*H).trace = y := by
  let u (z : ℝ × ℝ) := z.2+(1-q)*((z.1-z.2)/(p-q))
  let v (z : ℝ × ℝ) := z.2-q*((z.1-z.2)/(p-q))
  have hc : Continuous u := by unfold u; fun_prop
  have hd : Continuous v := by unfold v; fun_prop
  let o : ℝ × ℝ := (1,1)
  have i : u o ∈ Set.Ioo 0 2 := by norm_num [u,o]
  have j : v o ∈ Set.Ioo 0 2 := by norm_num [v,o]
  have e : ∀ᶠ z in 𝓝 o, u z ∈ Set.Ioo 0 2 ∧ v z ∈ Set.Ioo 0 2 :=
    (hc.continuousAt.eventually (isOpen_Ioo.mem_nhds i)).and
      (hd.continuousAt.eventually (isOpen_Ioo.mem_nhds j))
  obtain ⟨ε,hε,t⟩ := Metric.eventually_nhds_iff.mp e
  refine ⟨ε,hε,fun x y hx hy => ?_⟩
  have a := t (y:=(x,y)) (by simpa [Prod.dist_eq,Real.dist_eq,o] using And.intro hx hy)
  refine ⟨readout E (u (x,y)) (v (x,y)),readout_pos pr.pos pr.cap a.1.1.le a.2.1.le,
    readout_cap pr.pos pr.cap a.1.2.le a.2.2.le,?_,?_⟩
  · rw [readout_trace tx pr.first]
    congr 1
    dsimp [u,v]
    field_simp [(sub_pos.mpr pr.sep).ne']
    ring
  rw [readout_trace ty pr.second]
  congr 1
  dsimp [u,v]
  ring

end FlagSplice
