import ProbeBoundary

noncomputable section
namespace PacketSystems
open Set Topology
open scoped ENNReal
set_option maxHeartbeats 450000

variable {T : Type} [Fintype T] [DecidableEq T] {X : States T}

theorem spectrum_pos (g : CompatibleTargets X → ℝ) (hg : g ∈ spectrum X)
    (Z : CompatibleTargets X) : 0 ≤ g Z := by
  have c : IsClosed {f : CompatibleTargets X → ℝ | 0 ≤ f Z} :=
    isClosed_le continuous_const (continuous_apply Z)
  refine closure_minimal ?_ c hg
  rintro f ⟨p,hp,e⟩
  change 0 ≤ f Z
  rw [e]
  exact div_nonneg (p.nonneg _) hp.le

theorem spectrum_one (g : CompatibleTargets X → ℝ) (hg : g ∈ spectrum X) :
    g ⟨X,fun _ _ h => h⟩ = 1 := by
  let Z : CompatibleTargets X := ⟨X,fun _ _ h => h⟩
  have c : IsClosed {f : CompatibleTargets X → ℝ | f Z = 1} :=
    isClosed_eq (continuous_apply Z) continuous_const
  refine closure_minimal ?_ c hg
  rintro f ⟨p,hp,e⟩
  change f Z = 1
  exact (e Z).trans (div_self hp.ne')

theorem spectrum_pair_upper (Z W : CompatibleTargets X) (t : ℝ)
    (h : cutoff Z.val W.val t) : ∀ g ∈ spectrum X, t * g W ≤ g Z := by
  have c : IsClosed {g : CompatibleTargets X → ℝ | t * g W ≤ g Z} :=
    isClosed_le (continuous_const.mul (continuous_apply W)) (continuous_apply Z)
  refine closure_minimal ?_ c
  rintro f ⟨p,hp,e⟩
  change t * f W ≤ f Z
  calc
    t * f W = t * (p.eval W.val / p.eval X) := congrArg (t * ·) (e W)
    _ = t * p.eval W.val / p.eval X := (mul_div_assoc _ _ _).symm
    _ ≤ p.eval Z.val / p.eval X := (div_le_div_iff_of_pos_right hp).mpr (h p)
    _ = f Z := (e Z).symm

theorem spectrum_pair_lower (Z W : CompatibleTargets X) (t : ℝ)
    (h : ∀ g ∈ spectrum X, t * g W ≤ g Z) : cutoff Z.val W.val t := by
  intro p
  rcases (p.nonneg X).eq_or_lt with z|hp
  · obtain ⟨_,_,w⟩ := probe_bound W.property
    have e := w p
    rw [← z,mul_zero] at e
    have ew : p.eval W.val = 0 := le_antisymm e (p.nonneg W.val)
    exact (congrArg (t * ·) ew).trans_le ((mul_zero t).trans_le (p.nonneg Z.val))
  let f : CompatibleTargets X → ℝ := fun U => p.eval U.val / p.eval X
  have hf : f ∈ unitReadings X := ⟨p,hp,fun _ => rfl⟩
  have v : t * (p.eval W.val / p.eval X) ≤ p.eval Z.val / p.eval X :=
    h f (subset_closure hf)
  exact (div_le_div_iff_of_pos_right hp).mp ((mul_div_assoc _ _ _).trans_le v)

theorem spectrum_pair_cut (Z W : CompatibleTargets X) (t : ℝ) :
    cutoff Z.val W.val t ↔ ∀ g ∈ spectrum X, t * g W ≤ g Z :=
  ⟨spectrum_pair_upper Z W t,spectrum_pair_lower Z W t⟩

variable [Nonempty T]

theorem spectrum_pair_real (Z W : CompatibleTargets X) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal t ≤ rate Z.val W.val ↔
      ∀ g ∈ spectrum X, ENNReal.ofReal t * ENNReal.ofReal (g W) ≤ ENNReal.ofReal (g Z) := by
  rw [probe_criterion ht]
  refine (spectrum_pair_cut Z W t).trans ?_
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  rw [← ENNReal.ofReal_mul ht,ENNReal.ofReal_le_ofReal_iff (spectrum_pos g hg Z)]

theorem spectrum_pair (Z W : CompatibleTargets X) (a : ℝ≥0∞) :
    a ≤ rate Z.val W.val ↔
      ∀ g ∈ spectrum X, a * ENNReal.ofReal (g W) ≤ ENNReal.ofReal (g Z) := by
  by_cases h : a = ⊤
  · subst a
    constructor
    · intro u g hg
      have w : g W = 0 := by
        by_contra hn
        have p : 0 < g W := (spectrum_pos g hg W).lt_of_ne (Ne.symm hn)
        let t := g Z / g W + 1
        have pt : 0 ≤ t := add_nonneg (div_nonneg (spectrum_pos g hg Z) p.le) zero_le_one
        have e := (spectrum_pair_real Z W t pt).mp (le_trans le_top u) g hg
        rw [← ENNReal.ofReal_mul pt,ENNReal.ofReal_le_ofReal_iff (spectrum_pos g hg Z),
          ← le_div_iff₀ p] at e
        exact (lt_add_of_pos_right (g Z / g W) one_pos).not_ge e
      rw [w,ENNReal.ofReal_zero,mul_zero]
      exact bot_le
    · intro u
      by_contra! h
      obtain ⟨v,p,_⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
      apply p.not_ge
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (spectrum_pair_real Z W v v.property).mpr fun g hg =>
        (mul_le_mul_of_nonneg_right le_top bot_le).trans (u g hg)
  have e := spectrum_pair_real Z W a.toReal ENNReal.toReal_nonneg
  rwa [ENNReal.ofReal_toReal h] at e

end PacketSystems
