import NestRatePhysical
import NestEqualSupport
import NestStrictResult

noncomputable section
namespace NestTensor
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped ENNReal MatrixOrder ComplexOrder Kronecker
open CatalystCenterPetz (asymptoticRateOf)
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
open NestCompact NestOrder
variable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {r : ℝ}

include hy in
theorem face_repair (sub : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin)
    (ne : Y 0 ≠ Y 1) :
    ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      plainBlocks (mixedTarget (Y 0) (Y 1) t) Y (c+m) m := by
  rcases sub.eq_or_lt with e|l
  · simpa only [recover_rows] using equal_repair (hy 0) (hy 1) e ne
  · exact ⟨1,one_pos,fun m => by
      rw [add_comm]
      simpa only [recover_rows] using strict_repair (hy 0) (hy 1) l m⟩

def returns (y : M) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∃ d : D, R ((c+m) • smooth y d) (m • y)

theorem face_returns (sub : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin) :
    returns (pack hy) := by
  by_cases e : Y 0 = Y 1
  · have z : R 0 (pack hy) := by
      obtain ⟨Φ,p⟩ := constant_state_channel Unit _ (hy 1)
      change R (place Rows.blank) (pack hy)
      apply place_exact.mpr
      refine ⟨Φ,fun i => ?_⟩
      change Φ.apply (1:Sq Unit) = Y i
      rw [p,show (1:Sq Unit).trace = 1 by simp]
      fin_cases i <;> simp [e]
    refine ⟨1,one_pos,fun m => ⟨half,trans (drop _) ?_⟩⟩
    simpa using experiment.many z m
  obtain ⟨c,h,g⟩ := face_repair hy sub e
  refine ⟨c,h,fun m => ?_⟩
  obtain ⟨d,g,h⟩ := ((g m).and (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).exists
  exact ⟨⟨d,h⟩,(blocks (mixed_state (hy 0) (hy 1) h) hy _ _).mpr g⟩

theorem restore_bound {x y : M} {m n : ℕ} (q : 0 < n) (e : R (n•x) (m•y))
    {t : ℝ} (pt : 0 ≤ t) (a : span R x y ≤ ENNReal.ofReal t) : (m:ℝ) ≤ t*n :=
  (upper pt).mp a n q m e

theorem weak_ge (x y : M) : span R x y ≤ ⨅ d : D, span R x (smooth y d) :=
  le_iInf fun d => experiment.span_mono (smooth_drop y d)

theorem restored {x y : M} (h : returns y) :
    (⨅ d : D, span R x (smooth y d)) = span R x y := by
  obtain ⟨c,hc,k⟩ := h
  apply le_antisymm _ (weak_ge x y)
  by_contra! l
  obtain ⟨a,ha,b⟩ := exists_between l
  have ne := (l.trans_le le_top).ne
  have na := (b.trans_le le_top).ne
  let s := (span R x y).toReal
  let t := a.toReal
  have ps : 0 ≤ s := ENNReal.toReal_nonneg
  have eq : ENNReal.ofReal s = span R x y := ENNReal.ofReal_toReal ne
  have et : ENNReal.ofReal t = a := ENNReal.ofReal_toReal na
  have gt : s < t := lt_of_not_ge (fun h =>
    ha.not_ge (et.symm.le.trans ((ENNReal.ofReal_le_ofReal h).trans eq.le)))
  have v := sub_pos.mpr gt
  obtain ⟨m,w⟩ := exists_nat_gt (s*c/(t-s))
  have mp : 0 < (m:ℝ) := (by positivity : 0 ≤ s*c/(t-s)).trans_lt w
  have z : s*((c:ℝ)+m) ≤ t*m := by linarith [(div_lt_iff₀ v).mp w]
  obtain ⟨d,e⟩ := k m
  apply (b.trans_le (iInf_le _ d)).not_ge
  rw [← et, upper (ps.trans gt.le)]
  intro n hn j f
  have e' := experiment.many e j
  have f' := experiment.many f (c+m)
  rw [smul_smul,smul_smul,mul_comm j (c+m)] at e'
  rw [smul_smul,smul_smul] at f'
  have u := restore_bound (Nat.mul_pos (Nat.add_pos_left hc _) hn) (trans f' e') ps eq.ge
  push_cast at u
  apply le_of_mul_le_mul_right _ mp
  linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg n)]

include hx hy in
theorem face_value (sub : LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin) :
    weakValue X (Y 0) (Y 1) = asymptoticRateOf (plainBlocks X Y) := by
  rw [weak_physical hx hy,physical hx hy,restored (face_returns hy sub)]

end NestTensor
#print axioms NestTensor.face_repair
#print axioms NestTensor.returns
#print axioms NestTensor.face_returns
#print axioms NestTensor.restore_bound
#print axioms NestTensor.weak_ge
#print axioms NestTensor.restored
#print axioms NestTensor.face_value
