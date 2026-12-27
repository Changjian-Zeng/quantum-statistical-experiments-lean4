import CbsAux

namespace CriticalBlockStructure
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder

variable {T G : Type} [Fintype G]

/-- One scalar is required to work simultaneously for every ordered pair. -/
def dominationSet (K : T → Sq G) : Set ℝ :=
  {r : ℝ | 1 ≤ r ∧ ∀ i j, K i ≤ (r : ℂ) • K j}

/-- The dimension is that of the common range. The second term uses the
least admissible factor in the Loewner order. Both logarithms use base two. -/
def AuxiliaryCost (K : T → Sq G) (B : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (∀ i, Module.finrank ℂ (LinearMap.range (K i).mulVecLin) = d) ∧
    ∃ c : ℝ, IsLeast (dominationSet K) c ∧ B = Real.logb 2 d + Real.logb 2 c

variable {K : T → Sq G}

theorem AuxiliaryCost.nonneg {B : ℝ} (h : AuxiliaryCost K B) : 0 ≤ B := by
  obtain ⟨d,hd,_,c,hc,rfl⟩ := h
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact add_nonneg (Real.logb_nonneg (by norm_num) h1)
    (Real.logb_nonneg (by norm_num) hc.1.1)

theorem AuxiliaryCost.unique [Nonempty T] {B C : ℝ}
    (h : AuxiliaryCost K B) (g : AuxiliaryCost K C) : B = C := by
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨d,_,hd,c,hc,rfl⟩ := h
  obtain ⟨e,_,he,b,hb,rfl⟩ := g
  rw [(hd i).symm.trans (he i), hc.unique hb]

omit [Fintype G] in
theorem domination_closed (K : T → Sq G) : IsClosed (dominationSet K) := by
  rw [dominationSet, Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_Ici.inter (isClosed_iInter fun i => ?_)
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  exact isClosed_le continuous_const (Complex.continuous_ofReal.smul continuous_const)

variable [DecidableEq G]

theorem support_positive {A : Sq G} (ha : IsQuantumState A) :
    0 < Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have h0 : A = 0 := by
    apply Matrix.ext_col_iff.mpr
    intro i
    rw [← mulVec_single_one, ← mulVecLin_apply, he]
    rfl
  exact zero_ne_one (show (0 : ℂ) = 1 by simpa only [h0, trace_zero] using ha.2)

variable [Fintype T]

theorem domination_least (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) :
    ∃ c : ℝ, IsLeast (dominationSet K) c := by
  have hpair (p : T × T) : ∃ r : ℝ, 0 ≤ r ∧ K p.1 ≤ (r : ℂ) • K p.2 :=
    calib_dominated (hk p.1).1 (hk p.2).1 (hs p.1 p.2).le
  choose r _ hr using hpair
  obtain ⟨u,hu⟩ := (Set.finite_range r).bddAbove
  have hne : (dominationSet K).Nonempty := by
    refine ⟨max 1 u, le_max_left _ _, fun i j => (hr (i,j)).trans ?_⟩
    have hle : r (i,j) ≤ max 1 u := (hu ⟨(i,j),rfl⟩).trans (le_max_right _ _)
    exact smul_le_smul_of_nonneg_right (by exact_mod_cast hle) (hk j).1.nonneg
  exact ⟨_, (domination_closed K).isLeast_csInf hne ⟨1, fun _ h => h.1⟩⟩

theorem auxiliary_cost_exists [Nonempty T] (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) :
    ∃ B : ℝ, 0 ≤ B ∧ AuxiliaryCost K B := by
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨c,hc⟩ := domination_least hk hs
  let d := Module.finrank ℂ (LinearMap.range (K i).mulVecLin)
  have h : AuxiliaryCost K (Real.logb 2 d + Real.logb 2 c) := by
    refine ⟨d, support_positive (hk i), fun j => ?_, c, hc, rfl⟩
    rw [hs j i]
  exact ⟨_, h.nonneg, h⟩

end CriticalBlockStructure
