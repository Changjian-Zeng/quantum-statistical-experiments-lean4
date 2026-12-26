import QuantumSpectral.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace QuantumSpectral
open Set

variable {I : Type} [Fintype I]

def Prior (w : I → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- A multiplicative family of nonnegative vectors admits a single
normalized linear lower bound if every product has total at least one. -/
theorem multiplicative_prior (V : Set (I → ℝ)) (hne : V.Nonempty)
    (hn : ∀ v ∈ V, ∀ i, 0 ≤ v i)
    (hm : ∀ v ∈ V, ∀ w ∈ V, (fun i => v i * w i) ∈ V)
    (hl : ∀ v ∈ V, 1 ≤ ∑ i, v i) :
    ∃ w : I → ℝ, Prior w ∧ ∀ v ∈ V, 1 ≤ ∑ i, w i * v i := by
  classical
  obtain ⟨u,hu⟩ := hne
  let s := fun v : I → ℝ => ∑ i, v i
  have cs : Continuous s := continuous_finsetSum _ (fun i _ => continuous_apply i)
  let B := Set.Icc (0 : I → ℝ) (fun _ => s u)
  have cb : IsCompact B := isCompact_Icc
  have cut (v) (hv : v ∈ V) (h : s v ≤ s u) : v ∈ B :=
    ⟨hn _ hv,fun i =>
      (Finset.single_le_sum (s := Finset.univ) (f := v)
        (fun j _ => hn _ hv j) (Finset.mem_univ i)).trans h⟩
  let W := closure (V ∩ B)
  have compact : IsCompact W := cb.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_right cb.isClosed)
  have uw : u ∈ W := subset_closure ⟨hu,cut u hu le_rfl⟩
  obtain ⟨v,hv,small⟩ := compact.exists_isMinOn ⟨u,uw⟩ cs.continuousOn
  have vn : 0 ≤ v := (closure_minimal inter_subset_right cb.isClosed hv).1
  have ve : 1 ≤ s v := closure_minimal
    (show V ∩ B ⊆ {x | 1 ≤ s x} from fun _ h => hl _ h.1)
    (isClosed_le continuous_const cs) hv
  have vp := zero_lt_one.trans_le ve
  have minV (x) (hx : x ∈ V) : s v ≤ s x := by
    rcases le_total (s x) (s u) with h|h
    · exact small (subset_closure ⟨hx,cut x hx h⟩)
    · exact (small uw).trans h
  refine ⟨fun i => v i / s v, ⟨fun i => div_nonneg (vn i) vp.le,?_⟩,?_⟩
  · rw [← Finset.sum_div]
    exact div_self vp.ne'
  intro x hx
  have fix : Continuous (fun y : I → ℝ => s (fun i => y i * x i)) :=
    cs.comp (continuous_pi fun i => (continuous_apply i).mul continuous_const)
  have h : s v ≤ s (fun i => v i * x i) :=
    closure_minimal (show V ∩ B ⊆ {y | s v ≤ s (fun i => y i * x i)} from
      fun y hy => minV _ (hm y hy.1 x hx)) (isClosed_le continuous_const fix) hv
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact (one_le_div vp).mpr h

end QuantumSpectral
