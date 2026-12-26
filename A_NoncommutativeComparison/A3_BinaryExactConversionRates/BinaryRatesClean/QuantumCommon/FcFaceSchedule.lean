import QuantumCommon.FcFaceSize

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {w L t ε s c d : ℝ}

open Filter Topology

/-- A refinement schedule need not be monotone. Both infima here are
    attained by the corresponding threshold theorems. -/
theorem fcFace_schedule (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : WinFace X) (v : WinFace Y) {K : ℝ}
    (hK : -log (altMinimum u) - log (altMinimum v) ≤ K)
    (U : ∀ k : ℕ, WinFace (fun i => tensorPowerMat (X i) k))
    (V : ∀ k : ℕ, WinFace (fun i => tensorPowerMat (Y i) k))
    (D : ℕ → ℕ) (hD : Tendsto D atTop atTop) :
    Tendsto (fun k : ℕ =>
      (sInf {t : ℝ | ∃ C, AltLevel (U k) (V k) (exp t) 0 C} -
       sInf {t : ℝ | ∃ C, WinSDP (U k) (V k) (exp t) (fcFaceBlockNet K k (D k)) C}) / k)
      atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => K / (D k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hD)
  have hh : ∀ᶠ k : ℕ in atTop,
      0 ≤ (sInf {t : ℝ | ∃ C, AltLevel (U k) (V k) (exp t) 0 C} -
        sInf {t : ℝ | ∃ C, WinSDP (U k) (V k) (exp t) (fcFaceBlockNet K k (D k)) C}) / k ∧
      (sInf {t : ℝ | ∃ C, AltLevel (U k) (V k) (exp t) 0 C} -
        sInf {t : ℝ | ∃ C, WinSDP (U k) (V k) (exp t) (fcFaceBlockNet K k (D k)) C}) / k
        ≤ K / (D k : ℝ) := by
    filter_upwards [eventually_gt_atTop 0,hD.eventually (eventually_ge_atTop 2)] with k hk hd
    obtain ⟨m,g,hl,hu,hm,hg,_⟩ := fcFace_geo_power hx hy u v hK k hd (U k) (V k)
    have hm' : IsLeast {t : ℝ | ∃ C, AltLevel (U k) (V k) (exp t) 0 C} m :=
      ⟨(hm m).mpr le_rfl,fun t ht => (hm t).mp ht⟩
    have hg' : IsLeast {t : ℝ | ∃ C, WinSDP (U k) (V k) (exp t) (fcFaceBlockNet K k (D k)) C} g :=
      ⟨(hg g).mpr le_rfl,fun t ht => (hg t).mp ht⟩
    rw [hm'.csInf_eq,hg'.csInf_eq]
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
    refine ⟨div_nonneg hl hp.le,(div_le_iff₀ hp).mpr ?_⟩
    rw [div_mul_eq_mul_div,mul_comm K]
    exact hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (hh.mono fun _ he => he.1) (hh.mono fun _ he => he.2)

end QuantumCommon
