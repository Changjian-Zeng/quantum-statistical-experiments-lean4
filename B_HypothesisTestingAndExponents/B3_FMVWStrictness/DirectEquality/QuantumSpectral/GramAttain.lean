import QuantumSpectral.GramBlock
import QuantumSpectral.GramCompact
import QuantumSpectral.GramRoots

noncomputable section
namespace QuantumSpectral.Positive
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

variable {S T : Set (Space m)} {n : ℕ} {r : ℝ}

def formValues (X : Space m) (T : Set (Space m)) (n : ℕ) (r : ℝ) : Set ℝ :=
  {q | ∃ p : Space m → ℂ, Homogeneous n p ∧
    (∀ Y ∈ gramSet (augmentedTests T r), ‖p Y‖ ≤ 1) ∧ q = ‖p X‖^2}

def pointBest (X : Space m) (T : Set (Space m)) (n : ℕ) (r : ℝ) : ℝ :=
  sSup (formValues X T n r)

theorem point_max {Z : Space m} (hz : Z ∈ flatStates m) (T : Set (Space m))
    (hn : 0 < n) (r : ℝ) (X : Space m) :
    IsGreatest (formValues X T n r) (pointBest X T n r) := by
  let F := fun V : Space (m^n) => ‖evalWord n V X‖^2
  have cf : Continuous F := by unfold F evalWord; fun_prop
  obtain ⟨V,hV,e⟩ := (forms_compact hz T hn r).exists_isMaxOn (forms_nonempty T n r)
    cf.continuousOn
  have g : IsGreatest (formValues X T n r) (F V) := by
    refine ⟨⟨_,(homogeneous_iff _).mpr ⟨V,fun _ => rfl⟩,hV.2,rfl⟩,?_⟩
    rintro _ ⟨p,hp,b,rfl⟩
    obtain ⟨W,⟨hw,eq⟩,_⟩ := symmetric_represent p hp
    rw [eq]
    exact e (show W ∈ unitForms T n r from ⟨hw,fun Y hy => (eq Y) ▸ b Y hy⟩)
  unfold pointBest
  rw [g.csSup_eq]
  exact g

theorem point_lower {Z : Space m} (hz : Z ∈ flatStates m) (T : Set (Space m))
    (hn : 0 < n) (r : ℝ) : LowerSemicontinuous (fun X => pointBest X T n r) := by
  intro X a ha
  obtain ⟨p,hp,b,e⟩ := (point_max hz T hn r X).1
  change a < pointBest X T n r at ha
  rw [e] at ha
  have c : Continuous (fun Y => ‖p Y‖^2) := hp.poly.cont.norm.pow _
  filter_upwards [(c.tendsto X).eventually (lt_mem_nhds ha)] with Y hy
  exact lt_of_lt_of_le hy ((point_max hz T hn r Y).2 ⟨p,hp,b,rfl⟩)

theorem poly_minmax (hs : StateFamily S) (cs : IsCompact S) (T : Set (Space m))
    (hn : 0 < n) (r : ℝ) :
    (∀ X : Space m, IsGreatest (formValues X T n r) (pointBest X T n r)) ∧
    IsLeast ((fun X => pointBest X T n r) '' gramSources S) (polySuccess S T n r) ∧
    IsGreatest {q | supports S T n r q} (polySuccess S T n r) := by
  obtain ⟨Z,hZ⟩ := hs.1
  have g := point_max (hs.2 Z hZ) T hn r
  obtain ⟨X,hX,l⟩ := LowerSemicontinuousOn.exists_isMinOn
    (gram_nonempty hs) (gram_compact hs cs) ((point_lower (hs.2 Z hZ) T hn r).lowerSemicontinuousOn _)
  have w : IsGreatest {q | supports S T n r q} (pointBest X T n r) := by
    constructor
    · intro Y hy
      obtain ⟨p,hp,b,e⟩ := (g Y).1
      exact ⟨p,hp,b,(l (show Y ∈ gramSources S from hy)).trans_eq e⟩
    · intro q hq
      obtain ⟨p,hp,b,e⟩ := hq X hX
      exact e.trans ((g X).2 ⟨p,hp,b,rfl⟩)
  unfold polySuccess
  rw [w.csSup_eq]
  refine ⟨g,⟨⟨X,hX,rfl⟩,?_⟩,w⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact l hy

end QuantumSpectral.Positive
