import QuantumSpectral.StrongWorst
import QuantumSpectral.StrongClosureRate
import QuantumSpectral.OrderNet
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

variable {X : Space m} {a : ℝ}

def flatStates (m : ℕ) : Set (Space m) := {Y | Y.PosSemidef ∧ Y.trace = 1}

def augmentedTests (T : Set (Space m)) (r : ℝ) : Set (Space m) :=
  flatStates m ∪ (fun Y => Real.exp r • Y) '' T

theorem augmented_compact (ht : StateFamily T) (hc : IsCompact T) (r : ℝ) :
    IsCompact (augmentedTests T r) := by
  have sub : T ⊆ flatStates m := fun Y h => ht.2 Y h
  have hd : StateFamily (flatStates m) := ⟨ht.1.mono sub,fun _ h => h⟩
  have h : closure (flatStates m) = flatStates m :=
    Subset.antisymm (fun _ h => hd.closed_family.2 _ h) subset_closure
  have cp := hd.compact_closure
  rw [h] at cp
  exact cp.union (hc.image (continuous_id.const_smul (Real.exp r)))

theorem augmented_pos (ht : StateFamily T) (r : ℝ) (Y : ↥(augmentedTests T r)) :
    Y.val.PosSemidef := by
  obtain ⟨Y,hY⟩ := Y
  rcases hY with hY|⟨Z,hZ,rfl⟩
  · exact hY.1
  · exact (ht.2 Z hZ).1.smul (Real.exp_pos _).le

theorem Trial.exp_scale {f : Space m → ℝ} (hf : Trial m n f) (hx : X.PosSemidef) (a : ℝ) :
    f (Real.exp a • X) = Real.exp ((n:ℝ)*a) * f X := by
  rw [hf.scaling hx (Real.exp_pos a).le,Real.exp_nat_mul]

theorem Trial.multiply {f : Space m → ℝ} (hf : Trial m n f) {c : ℝ} (hc : 0 ≤ c) :
    Trial m n (fun Y => c * f Y) := by
  obtain ⟨A,ha,e⟩ := hf
  refine ⟨c • A,ha.smul hc,fun Y hY => ?_⟩
  dsimp only
  rw [e Y hY,expectation,expectation,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

theorem Trial.subunit {f : Space m → ℝ} (hf : Trial m n f) (hn : 0 < n)
    (h : ∀ Y ∈ flatStates m, f Y ≤ 1) {Z : Space m} (hz : sq Z ≤ 1) :
    f (Z*Zᴴ) ≤ 1 := by
  let D := Z*Zᴴ
  have hd : D.PosSemidef := posSemidef_self_mul_conjTranspose _
  by_cases hp : 0 < f D
  · have ht := positive_trace_of_trial hd hn hf hp
    have hu : D.trace.re ≤ 1 := by
      unfold D; rw [Matrix.trace_mul_comm]; exact hz
    have eq : D.trace = (D.trace.re:ℂ) := by
      exact Complex.ext rfl (Complex.nonneg_iff.mp hd.trace_nonneg).2.symm
    have hm : (D.trace.re)⁻¹ • D ∈ flatStates m := by
      refine ⟨hd.smul (by positivity : 0 ≤ (D.trace.re)⁻¹),?_⟩
      rw [trace_smul,Complex.real_smul,Complex.ofReal_inv,eq]
      simp [ht.ne']
    have u := h _ hm
    rw [hf.scaling hd (inv_pos.mpr ht).le] at u
    exact (le_mul_of_one_le_left hp.le
      (one_le_pow₀ (one_le_inv₀ ht |>.mpr hu))).trans u
  · exact (le_of_not_gt hp).trans zero_le_one

theorem rate_upper_test (hs : StateFamily S) (ht : StateFamily T) (hn : 0 < n)
    (ha : a ≤ strongRate S T r) (hp : StrongFeasible S T n r p) :
    Real.exp ((n:ℝ)*a)*p ≤ 1 := by
  have e := (le_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hn)).mp
    (ha.trans (rate_block hs ht hn r))
  have h : p ≤ Real.exp (-((n:ℝ)*a)) :=
    (hp.le_best hs).trans ((Real.log_le_iff_le_exp (best_bounds hs ht n r).1).mp (by linarith))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← Real.exp_add, add_neg_cancel,Real.exp_zero]

theorem exp_equiv (n : ℕ) (r x : ℝ) :
    Real.exp ((n:ℝ)*r)*x ≤ 1 ↔ x ≤ Real.exp (-(n:ℝ)*r) := by
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]

theorem rate_from_trials (hx : X ∈ flatStates m) (ht : StateFamily T)
    (h : TrialMax (fun Y : ↥(augmentedTests T r) => Y.val) (Real.exp a • X)) :
    a ≤ strongRate {X} T r := by
  have hs : StateFamily ({X} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact hx⟩
  by_contra! lt
  obtain ⟨k,hk,p,hp,f,hf,lo,hi⟩ := (rate_strict hs ht).mp lt
  obtain ⟨⟨Y,hY⟩,hy⟩ := h k f hf.trial
  rw [hf.trial.exp_scale hx.1] at hy
  apply hp.not_ge
  apply (lo X rfl).trans
  apply (exp_equiv k a (f X)).mp
  apply hy.trans
  rcases hY with y|⟨Z,hZ,rfl⟩
  · exact (hf.bounds y.1 y.2).2
  · change f (Real.exp r • Z) ≤ 1
    rw [hf.trial.exp_scale (ht.2 Z hZ).1]
    exact (exp_equiv _ _ _).mpr (hi Z hZ)

end QuantumSpectral
