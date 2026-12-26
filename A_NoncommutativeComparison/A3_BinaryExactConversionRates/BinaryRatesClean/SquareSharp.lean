import BothConclusion

noncomputable section
namespace SlopeForms
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory JointGrid

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R : ℝ}

def SharpSquare (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) (R : ℝ) : Prop :=
  ∀ x : ℝ, R < x → ¬ SquareRate Z B x

theorem square_obstruction (h : SquareRate Z B R) {x : ℝ} (hx : R < x)
    (bad : ¬ SquareRate Z B x) :
    ∃ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < atG B u v ∧ atG Z u v / atG B u v < x := by
  by_contra! q
  apply bad
  intro u v hu hv
  by_cases d : 0 < atG B u v
  · exact (le_div_iff₀ d).mp (q u v hu hv d)
  exact (mul_le_mul_of_nonpos_right hx.le (le_of_not_gt d)).trans (h u v hu hv)

theorem sharp_square_iff (h : SquareRate Z B R) :
    SharpSquare Z B R ↔ ∀ ε : ℝ, 0 < ε →
      ∃ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
        0 < atG B u v ∧ atG Z u v / atG B u v < R + ε := by
  constructor
  · intro a ε he
    have lt : R < R + ε := lt_add_of_pos_right _ he
    exact square_obstruction h lt (a _ lt)
  · intro q x hx r
    obtain ⟨u, v, hu, hv, d, lt⟩ := q (x - R) (sub_pos.mpr hx)
    rw [show R + (x - R) = x by ring] at lt
    exact lt.not_ge ((le_div_iff₀ d).mpr (r u v hu hv))

theorem sharp_square_of_eq {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (d : 0 < atG B u v)
    (e : R * atG B u v = atG Z u v) : SharpSquare Z B R := by
  intro x hx r
  exact (mul_lt_mul_of_pos_right hx d).not_ge ((r u v hu hv).trans_eq e.symm)

theorem sharp_square_of_ratio {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (d : 0 < atG B u v)
    (e : atG Z u v / atG B u v = R) : SharpSquare Z B R :=
  sharp_square_of_eq hu hv d ((div_eq_iff d.ne').mp e).symm

end SlopeForms

#print axioms SlopeForms.SharpSquare
#print axioms SlopeForms.square_obstruction
#print axioms SlopeForms.sharp_square_iff
#print axioms SlopeForms.sharp_square_of_eq
#print axioms SlopeForms.sharp_square_of_ratio
