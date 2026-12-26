import QuantumSpectral.StrongBase
import QuantumSpectral.EffectDomain
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

theorem StateFamily.single (hs : StateFamily S) {Z} (hz : Z ∈ S) :
    StateFamily ({Z} : Set (Space m)) := by
  refine ⟨singleton_nonempty _, ?_⟩
  rintro _ rfl
  exact hs.2 _ hz

theorem StrongFeasible.weaken (h : StrongFeasible S T n r p) (he : q ≤ p) :
    StrongFeasible S T n r q := by
  obtain ⟨f,hf,hp,ht⟩ := h
  exact ⟨f,hf,fun Z hz => he.trans (hp Z hz),ht⟩

theorem StrongFeasible.restrict {U V : Set (Space m)} (h : StrongFeasible S T n r p)
    (hu : U ⊆ S) (hv : V ⊆ T) (he : s ≤ r) : StrongFeasible U V n s p := by
  obtain ⟨f,hf,hp,ht⟩ := h
  exact ⟨f,hf,fun Z hz => hp Z (hu hz),fun Z hz => (ht Z (hv hz)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (by simp)))⟩

theorem feasible_zero (S T : Set (Space m)) (n : ℕ) (r : ℝ) :
    StrongFeasible S T n r 0 := by
  refine ⟨fun _ => 0, ⟨0, ⟨PosSemidef.zero, by simpa using
    (PosSemidef.one : (1 : Space (m^n)).PosSemidef)⟩,fun Z _ => ?_⟩,
    fun _ _ => le_rfl, fun _ _ => (Real.exp_pos _).le⟩
  simp [expectation]

private def admissible (S T : Set (Space m)) (n : ℕ) (r : ℝ) :
    Set (Space (m^n) × ℝ) :=
  ({A | Eff A} ×ˢ Icc 0 1) ∩
   ((⋂ Z ∈ S, {x | x.2 ≤ expectation (matTensorPow Z n) x.1}) ∩
    (⋂ Z ∈ T, {x | expectation (matTensorPow Z n) x.1 ≤ Real.exp (-(n:ℝ)*r)}))

private theorem admissible_compact (S T : Set (Space m)) (n : ℕ) (r : ℝ) :
    IsCompact (admissible S T n r) := by
  have ce (Z : Space m) : Continuous (fun x : Space (m^n) × ℝ =>
      expectation (matTensorPow Z n) x.1) := by
    unfold expectation
    fun_prop
  exact ((effect_compact _).prod isCompact_Icc).inter_right
    ((isClosed_iInter fun Z => isClosed_iInter fun _ => isClosed_le continuous_snd (ce Z)).inter
      (isClosed_iInter fun Z => isClosed_iInter fun _ => isClosed_le (ce Z) continuous_const))

private theorem feasible_admissible (hs : StateFamily S) (ht : StateFamily T)
    (h : StrongFeasible S T n r p) (h1 : p ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ admissible S T n r, x.2 = p := by
  obtain ⟨f,⟨A,ha,hf⟩,hp,hb⟩ := h
  refine ⟨(A,p), ⟨⟨ha,h1⟩, ?_,?_⟩, rfl⟩
  · simp only [mem_iInter, mem_ofPred_eq]
    intro Z hz
    exact (hp Z hz).trans_eq (hf Z (hs.2 Z hz).1)
  · simp only [mem_iInter, mem_ofPred_eq]
    intro Z hz
    exact (hf Z (ht.2 Z hz).1).symm.trans_le (hb Z hz)

theorem optimum_of_ceiling (hs : StateFamily S) (ht : StateFamily T) (n : ℕ) (r : ℝ)
    (hb : ∀ p, StrongFeasible S T n r p → p ≤ 1) :
    StrongFeasible S T n r (bestSuccess S T n r) := by
  obtain ⟨x,hx,_⟩ := feasible_admissible hs ht (feasible_zero S T n r) (by simp)
  obtain ⟨y,hy,hm⟩ := (admissible_compact S T n r).exists_isMaxOn ⟨x,hx⟩
    continuous_snd.continuousOn
  have hf : StrongFeasible S T n r y.2 := by
    refine ⟨fun Z => expectation (matTensorPow Z n) y.1, ⟨y.1,hy.1.1,fun _ _ => rfl⟩,?_,?_⟩
    · simpa only [mem_iInter,mem_ofPred_eq] using hy.2.1
    · simpa only [mem_iInter,mem_ofPred_eq] using hy.2.2
  apply hf.weaken
  apply csSup_le (show {p | StrongFeasible S T n r p}.Nonempty from ⟨0,feasible_zero _ _ _ _⟩)
  intro p hp
  by_cases h : 0 ≤ p
  · obtain ⟨z,hz,rfl⟩ := feasible_admissible hs ht hp ⟨h,hb p hp⟩
    exact hm hz
  · exact (le_of_not_ge h).trans hy.1.2.1

end QuantumSpectral
