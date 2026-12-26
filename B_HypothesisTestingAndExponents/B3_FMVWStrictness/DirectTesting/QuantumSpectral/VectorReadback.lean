import QuantumSpectral.ChartLaw
import QuantumSpectral.VectorHull

/-! A single compact family of invertible alternatives tests the ordinary
polynomial hull. Only the null state varies with the point. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {V : Set (Fin m → ℂ)} {w : Fin m → ℂ}

def vectorStates (V : Set (Fin m → ℂ)) :=
  chartAlt (firstCorner m) '' (columnEncode '' V)

def vectorSource (w : Fin m → ℂ) :=
  chartNull (firstCorner m) (columnEncode w)

theorem vector_states_full (hm : 0 < m) (ne : V.Nonempty) (ck : IsCompact V)
    (sub : ∀ z ∈ V, ∑ i, ‖z i‖^2 ≤ 1) :
    StateFamily (vectorStates V) ∧ IsCompact (vectorStates V) ∧
    ∀ B ∈ vectorStates V, IsUnit B ∧ (slope m / 2) • (1 : Space (m+1)) ≤ B := by
  have hp := firstCorner_spec m
  have hs : columnEncode '' V ⊆ columnBall (firstCorner m) := by
    rintro _ ⟨z,hz,rfl⟩
    exact columnEncode_mem (sub _ hz)
  refine ⟨chart_family hm hp (ne.image _) hs,chart_compact _ (ck.image
    (columnEncode_continuous m)),?_⟩
  rintro _ ⟨Z,hZ,rfl⟩
  exact ⟨chartAlt_unit hm hp (hs hZ),chartAlt_lower hm hp (hs hZ)⟩

theorem vector_source_full (hm : 0 < m) (hw : ∑ i, ‖w i‖^2 ≤ 1) :
    vectorSource w ∈ flatStates (m+1) ∧ IsUnit (vectorSource w) ∧
      slope m • (1 : Space (m+1)) ≤ vectorSource w :=
  ⟨chartNull_state hm (firstCorner_spec m) (columnEncode_mem hw),
   chartNull_unit hm (firstCorner_spec m) (columnEncode_mem hw),
   chartNull_lower hm (firstCorner_spec m) (columnEncode_mem hw)⟩

theorem vector_readback (hm : 0 < m) (ne : V.Nonempty) (ck : IsCompact V)
    (sub : ∀ z ∈ V, ∑ i, ‖z i‖^2 ≤ 1) (hw : ∑ i, ‖w i‖^2 ≤ 1)
    (hr : Real.log 4 ≤ r) :
    strongRate {vectorSource w} (vectorStates V) r ≤ r - Real.log 2 ∧
    (strongRate {vectorSource w} (vectorStates V) r = r - Real.log 2 ↔ w ∈ vectorHull V) ∧
    ((1/2:ℝ) • vectorSource w ∈ bareRegion (vectorStates V) ↔ w ∈ vectorHull V) := by
  have hs : columnEncode '' V ⊆ columnBall (firstCorner m) := by
    rintro _ ⟨z,hz,rfl⟩
    exact columnEncode_mem (sub _ hz)
  have h : Real.exp (-r) ≤ 1/4 := by
    have t := Real.exp_le_exp.mpr (neg_le_neg hr)
    rwa [Real.exp_neg (Real.log 4),Real.exp_log (by norm_num : (0:ℝ) < 4),← one_div] at t
  have th := chart_law hm (firstCorner_spec m) (ne.image _)
    (ck.image (columnEncode_continuous m)) hs (columnEncode_mem hw) h
  dsimp only at th
  rw [vector_hull_iff] at th
  exact th

end QuantumSpectral
