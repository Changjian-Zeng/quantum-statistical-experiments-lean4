import ArcCoefficients
import UniformValue

/-! Ordered positive columns, including multiplicity, on finite families of arbitrary shapes. -/
noncomputable section
namespace ArcFamily
open TraceStates JointGrid SingleSign CongruentForms QCert Matrix
open PeakForms ExteriorPowers Real
open scoped ComplexOrder MatrixOrder

set_option maxHeartbeats 2000000
variable {L : Type} {X : Packet L} {g : Packet L → ℝ}

abbrev Column (X : Packet L) := Fin (Fintype.card X.D) → ℝ

structure Roots (g : Packet L → ℝ) (X : Packet L) (x : Column X) : Prop where
  pos : ∀ i, 0 < x i
  ordered : Antitone x
  sum : ∑ i, x i = g X
  exterior : ∀ A, Exterior X A → ∀ n, symmetric x n = g (A n)

theorem Roots.coeff {x : Column X} (r : Roots g X x) {A : ℕ → Packet L}
    (a : Exterior X A) (n : ℕ) :
    (∏ i, (1 + Polynomial.C (x i : ℂ) * Polynomial.X)).coeff n = (g (A n) : ℂ) := by
  rw [symmetric_coeff, r.exterior A a]

theorem Roots.unique {x y : Column X} (r : Roots g X x) (s : Roots g X y) : x = y := by
  obtain ⟨A, a, _⟩ := exterior_rows X
  exact ordered_unique r.pos s.pos r.ordered s.ordered fun n =>
    (r.exterior A a n).trans (s.exterior A a n).symm

theorem root_prefix [Fintype L] {c : L → ℝ} (h : Ordinary c g)
    (total : ∑ i, c i = 1) (X : Packet L) [Nonempty X.D] :
    ∃ x : Column X, Roots g X x ∧ ∀ A, Exterior X A →
      ∀ n (hn : n ≤ Fintype.card X.D), symRadius c g (A n) = initial x n hn := by
  obtain ⟨B, b, endRows⟩ := exterior_rows X
  obtain ⟨w, r⟩ := ordinary_roots h endRows (actual_newton h X b endRows) (read_cycles h X)
  obtain ⟨e, m⟩ := sorted_index w
  refine ⟨fun i => w (e i), ⟨fun i => r.pos _, m, (e.sum_comp w).trans r.total, ?_⟩, ?_⟩
  · intro A a n
    rw [symmetric_reindex, ← exterior_unique h b a]
    exact Complex.ofReal_injective ((symmetric_coeff w n).symm.trans (r.coeff n))
  · intro A a n hn
    have f := exterior_prefix (roots_match h r) r.pos a e m n hn
    rwa [total, Real.rpow_one] at f

variable {M : ∀ W : Packet L, Sq W.D}

def EigenColumn (m : Compatible M) (X : Packet L) (x : Column X) : Prop :=
  Antitone x ∧ ∃ e : Fin (Fintype.card X.D) ≃ X.D,
    ∀ i, x i = (m.pos X).1.eigenvalues (e i)

theorem eigen_exists (m : Compatible M) (X : Packet L) : ∃ y, EigenColumn m X y := by
  obtain ⟨e, order⟩ := sorted_index (m.pos X).1.eigenvalues
  exact ⟨_, order, e, fun i => rfl⟩

theorem EigenColumn.pos {m : Compatible M} {y : Column X} (e : EigenColumn m X y) :
    ∀ i, 0 < y i := by
  obtain ⟨_, t, eq⟩ := e
  intro i
  rw [eq]
  exact (m.pos X).eigenvalues_pos _

theorem EigenColumn.prefix {m : Compatible M} {y : Column X} (e : EigenColumn m X y)
    {A : ℕ → Packet L} (a : Exterior X A) (k : ℕ) (hk : k ≤ Fintype.card X.D) :
    topValue M 1 (A k) = initial y k hk := by
  have : Nonempty (A k).D := (exterior_inhabited a k).mpr hk
  have : Nonempty (WedgeIndex X.D k) := wedge_nonempty hk
  obtain ⟨t, f⟩ := matrix_wedge m a k
  have eq := peak_transport (y := wedgeList (m.pos X).1.eigenvalues k) t f
  obtain ⟨order, u, hu⟩ := e
  have e' : y = fun i => (m.pos X).1.eigenvalues (u i) := funext hu
  rw [e'] at order ⊢
  rw [top_eigen _ (m.pos _), Real.rpow_one, eq, wedge_peak (m.pos X).eigenvalues_pos u order hk]
  rfl

theorem EigenColumn.roots {m : Compatible M} {y : Column X} (e : EigenColumn m X y) :
    Roots (traceValue M 1) X y := by
  refine ⟨e.pos, e.1, ?_, ?_⟩
  · obtain ⟨_, t, ht⟩ := e
    rw [trace_eigen X (m.pos X)]
    simp only [ht, Real.rpow_one]
    exact t.sum_comp _
  · intro A a n
    obtain ⟨t, ht⟩ := matrix_wedge m a n
    obtain ⟨_, f, hf⟩ := e
    rw [funext hf, symmetric_reindex, trace_eigen _ (m.pos _)]
    simp only [Real.rpow_one, ht]
    exact (t.sum_comp (wedgeList (m.pos X).1.eigenvalues n)).symm

theorem finite_columns [Fintype L] {c : L → ℝ} (h : Ordinary c g)
    (total : ∑ l, c l = 1) {I : Type*} {F : I → ∀ W : Packet L, Sq W.D}
    (m : ∀ i, Compatible (F i)) (pk : CommonPeak c g F)
    {J : Type} [Fintype J] (W : J → Packet L)
    (x : ∀ j, Column (W j)) (hx : ∀ j, Roots g (W j) (x j)) (nw : ∀ j, Nonempty (W j).D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (i : I) (y : ∀ j, Column (W j)), (∀ j, EigenColumn (m i) (W j) (y j)) ∧
      ∀ j k, |log (x j k) - log (y j k)| < ε := by
  classical
  choose A a _ using fun j => exterior_rows (W j)
  let K := (j : J) × Fin (Fintype.card (W j).D + 1)
  let Z : K → Packet L := fun p => A p.1 p.2.val
  have nz (p : K) : Nonempty (Z p).D :=
    (exterior_inhabited (a p.1) _).mpr (Nat.le_of_lt_succ p.2.isLt)
  obtain ⟨i, bound⟩ := uniform_logs (ordinary_top h)
    (fun i => compatible_top (m i)) pk Z nz (show 0 < ε / 3 by positivity)
  choose y hy using fun j => eigen_exists (m i) (W j)
  refine ⟨i, y, hy, fun j k => ?_⟩
  have : Nonempty (W j).D := nw j
  obtain ⟨w, hw, pref⟩ := root_prefix h total (W j)
  rw [(hx j).unique hw]
  refine lt_of_le_of_lt (initial_distance hw.pos (hy j).pos (δ := ε / 3) ?_ k) (by linarith)
  intro l hl
  rw [← pref _ (a j), ← (hy j).prefix (a j)]
  exact bound ⟨j, ⟨l, Nat.lt_succ_of_le hl⟩⟩

end ArcFamily
