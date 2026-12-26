import PowerWitness

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V G H : Matrix O O ℂ} {s P : ℝ} {χ : ℝ → ℝ}

def character (β : Option ℝ) (x : ℝ) : ℝ :=
  match β with
  | some b => x ^ b
  | none => if x = 1 then 1 else 0

theorem character_normal (β : Option ℝ) : Normal (character β) := by
  cases β with
  | some b => exact ⟨fun _ p _ => Real.rpow_nonneg p.le _,Real.one_rpow _⟩
  | none =>
    refine ⟨?_,by simp [character]⟩
    intro x _ _
    change 0 ≤ if x = 1 then (1:ℝ) else 0
    split <;> simp

theorem measured (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (f : Extended (Pure X Y) U V)
    (n : Normal χ) (g : G.PosSemidef) (h : H.PosSemidef) (p : 0 ≤ s) (q : s < 1)
    (bound : Bound X Y (U+V) V G H χ s P) :
    P ≤ (G*U).trace.re + (H*V).trace.re := by
  have k (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
      P ≤ (G*blend d U V).trace.re + (H*V).trace.re := by
    obtain ⟨a⟩ := (path_tables hx hy e tx ty hu hv tu tv).mp f d hd hd'
    have t : (blend d U V).trace = 1 := by
      simp only [blend,trace_add,trace_smul,tu,tv,← add_smul,sub_add_cancel,one_smul]
    obtain ⟨z,b⟩ := peak_exists a hx hy tx ty t tv
    have u : blend d U V ≤ U + V := by
      have l := smul_le_smul_of_nonneg_right (show 1-d ≤ 1 by linarith) hu.nonneg
      have r := smul_le_smul_of_nonneg_right hd'.le hv.nonneg
      rw [one_smul] at l r
      exact add_le_add l r
    exact trial_bound z b n g h p q u le_rfl bound
  have lim : Tendsto (fun d : ℝ => (G*blend d U V).trace.re + (H*V).trace.re)
      (𝓝[>] 0) (𝓝 ((G*U).trace.re + (H*V).trace.re)) := by
    have c : Continuous (fun d : ℝ => (G*blend d U V).trace.re + (H*V).trace.re) := by
      unfold blend
      fun_prop
    simpa [ContinuousWithinAt,blend] using c.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with d a b
  exact k d a b

theorem original (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : ¬ Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (f : Extended (Pure X Y) U V) (β : Option ℝ)
    (g : G.PosSemidef) (h : H.PosSemidef) (p : 0 ≤ s) (q : s < 1)
    (bound : Bound X Y (U+V) V G H (character β) s P) :
    P ≤ (G*U).trace.re + (H*V).trace.re := by
  have k : ¬ ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0 := fun z => e (Or.inl z)
  push Not at k
  exact measured hx hy k tx ty hu hv tu tv f (character_normal β) g h p q bound

end FlagPowers
