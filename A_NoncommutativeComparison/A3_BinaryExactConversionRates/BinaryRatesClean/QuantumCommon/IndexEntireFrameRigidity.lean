import QuantumCommon.IndexEntireFrameCovered
import Mathlib.Algebra.Ring.GeomSum

/-! A single positive block conversion with saturated quadratic traces
preserves every ordered relative moment of the original systems. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Set Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1900000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {R : Sq I} {n : ℕ}

theorem index_mpow_tensorPower (hr : R.PosDef) (t : ℝ) (n : ℕ) :
    mpow (tensorPowerMat R n) t = tensorPowerMat (mpow R t) n := by
  have h := indexMean_tensorPower (hasMean_from_one hr t) n
  rw [tensorPowerMat_one] at h
  exact hasMean_unique (hasMean_from_one (tensorPowerMat_posDef hr n) t) h

theorem index_word_power_at (u : τ) (hx : ∀ i, (X i).PosDef) (n : ℕ) (l : List τ) (t : ℝ) :
    indexWordTraceAt (tensorPowerMat (X u) n) (fun i => tensorPowerMat (X i) n) l t =
      indexWordTraceAt (X u) X l t ^ n := by
  have e : indexWordAt (fun i => indexRelative (tensorPowerMat (X u) n)
      (tensorPowerMat (X i) n)) l t =
      tensorPowerMat (indexWordAt (fun i => indexRelative (X u) (X i)) l t) n := by
    induction l with
    | nil =>
      change 1 = tensorPowerMat (1 : Sq I) n
      rw [tensorPowerMat_one]
    | cons i l ih =>
      have h : indexRelative (tensorPowerMat (X u) n) (tensorPowerMat (X i) n) =
          tensorPowerMat (indexRelative (X u) (X i)) n := by
        rw [indexRelative,index_mpow_tensorPower (hx u),tensorPowerMat_mul,tensorPowerMat_mul]
        rfl
      simp only [indexWordAt,indexWord,List.map_cons,List.prod_cons,h,
        index_mpow_tensorPower (indexRelative_pos (hx u) (hx i))] at ih ⊢
      rw [ih,tensorPowerMat_mul]
  rw [indexWordTraceAt,indexWordTraceAt,e,index_mpow_tensorPower (hx u),
    tensorPowerMat_mul,tensorPowerMat_mul,tensorPowerMat_trace]

theorem index_word_power (u : τ) (hx : ∀ i, (X i).PosDef) (n : ℕ) (l : List τ) :
    indexWordTrace (tensorPowerMat (X u) n) (fun i => tensorPowerMat (X i) n) l =
      indexWordTrace (X u) X l ^ n := by
  have e := index_word_power_at u hx n l 1
  rwa [indexWordTraceAt_one u (X := fun i => tensorPowerMat (X i) n)
    (fun i => tensorPowerMat_posDef (hx i) n),indexWordTraceAt_one u hx] at e

theorem index_analytic_root {f g : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1)
    (hn : 0 < n) (h : ∀ t, f t ^ n = g t ^ n) : f = g := by
  let p := fun t => ∑ i ∈ Finset.range n, f t ^ i * g t ^ (n - 1 - i)
  have hc : ContinuousAt p 0 := by
    have h₁ := (hf 0 (mem_univ _)).continuousAt
    have h₂ := (hg 0 (mem_univ _)).continuousAt
    unfold p
    fun_prop
  have hp : p 0 ≠ 0 := by simp [p,hf₀,hg₀,hn.ne']
  apply hf.eq_of_eventuallyEq hg (z₀ := (0 : ℝ))
  refine (hc.eventually_ne hp).mono fun t ht => ?_
  have e : p t * (f t - g t) = 0 := (geom_sum₂_mul (f t) (g t) n).trans (sub_eq_zero.mpr (h t))
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ht)

theorem indexWordTraceAt_zero (u : τ) (hx : ∀ i, State (X i)) (l : List τ) :
    indexWordTraceAt (X u) X l 0 = 1 := by
  rw [indexWordTraceAt,indexWordAt_zero (fun i => indexRelative_pos (hx u).1 (hx i).1),
    Matrix.mul_one,(mean_sqrt_products (hx u).1).1,(hx u).2]

theorem index_word_rigid_at [Fintype τ] (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h₂ : ∀ i, indexWordTrace (X u) X [i,i] = indexWordTrace (Y u) Y [i,i])
    (hn : 0 < n) (h : indexCovered X Y n n) (l : List τ) :
    indexWordTraceAt (X u) X l = indexWordTraceAt (Y u) Y l := by
  let _ : Nonempty τ := ⟨u⟩
  have hX (i : τ) := (hx i).1
  have hY (i : τ) := (hy i).1
  obtain ⟨K,f,d,D,hd,he⟩ := (indexCovered_iff_faithful
    (fun i => ⟨(hX i).posSemidef,(hx i).2⟩) (indexState_supported hx)
    (fun i => ⟨(hY i).posSemidef,(hy i).2⟩)).mp h
  apply index_analytic_root
    (index_word_analytic (fun i => indexRelative_pos (hX u) (hX i)) l _)
    (index_word_analytic (fun i => indexRelative_pos (hY u) (hY i)) l _)
    (indexWordTraceAt_zero u hx l) (indexWordTraceAt_zero u hy l) hn
  intro t
  change indexWordTraceAt (X u) X l t ^ n = indexWordTraceAt (Y u) Y l t ^ n
  rw [← index_word_power_at u hX,← index_word_power_at u hY]
  apply index_word_relative_at (X := fun i => tensorPowerMat (X i) n)
    (Y := fun i => tensorPowerMat (Y i) n) u (fun i => tensorPowerMat_posDef (hX i) n)
    (fun i => tensorPowerMat_posDef (hY i) n) hd _ he l t
  intro i
  rw [index_word_power u hX,index_word_power u hY,h₂]

theorem index_word_rigid [Fintype τ] (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h₂ : ∀ i, indexWordTrace (X u) X [i,i] = indexWordTrace (Y u) Y [i,i])
    (hn : 0 < n) (h : indexCovered X Y n n) (l : List τ) :
    indexWordTrace (X u) X l = indexWordTrace (Y u) Y l := by
  have e := congrFun (index_word_rigid_at u hx hy h₂ hn h l) 1
  rwa [indexWordTraceAt_one u (fun i => (hx i).1),indexWordTraceAt_one u (fun i => (hy i).1)] at e

end QuantumCommon
