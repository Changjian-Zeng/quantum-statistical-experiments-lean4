import SymmetricLaw

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open PeakForms Real
variable [Fintype L] {I : Type*} {J : Type*} {M : I → ∀ W : Packet L, Sq W.D}

def DimensionPeak (v : L → ℝ) (g : Packet L → ℝ)
    (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∃ i,
    symRadius v g X * topValue (M i) 1 Y ≤
      (2 * (Fintype.card Y.D : ℝ)) * (symRadius v g Y * topValue (M i) 1 X)

theorem peak_iff_dimension (r : Ordinary v g) (m : ∀ i, Compatible (M i)) :
    CommonPeak v g M ↔ DimensionPeak v g M := by
  constructor
  · intro p X Y hx hy
    have a : (1:ℝ) ≤ Fintype.card Y.D := by exact_mod_cast (Fintype.card_pos (α:=Y.D))
    exact p X Y hx hy _ (by linarith)
  intro p X Y hx hy u hu
  have pos (i : I) (W : Packet L) (h : Nonempty W.D) := (compatible_top (m i)).pos W h
  apply remove_dimension (sym_nonneg r X) (sym_nonneg r Y)
    (fun i => (pos i X hx).le) (fun i => (pos i Y hy).le) (Fintype.card Y.D) _ u hu
  intro n _
  have xi := sym_inhabited X n
  have yi := sym_inhabited Y n
  obtain ⟨i,h⟩ := p _ _ xi yi
  rw [ordinary_symmetric_top r,ordinary_symmetric_top r,matrix_symmetric_top (m i),
    matrix_symmetric_top (m i)] at h
  refine ⟨i,h.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_left (sym_dim Y n) (by norm_num)
  · exact mul_nonneg (pow_nonneg (sym_nonneg r Y) _) (pow_nonneg (pos i X hx).le _)

theorem finite_approximation (r : Ordinary v g) (m : ∀ i, Compatible (M i))
    (p : DimensionPeak v g M) (W : J → Packet L) [Fintype J]
    (nw : ∀ j, Nonempty (W j).D) {ε : ℝ} (e : 0 < ε) :
    ∃ i, ∀ j, |log (g (W j)) - log (traceValue (M i) (∑ l,v l) (W j))| < ε :=
  simultaneous r m ((peak_iff_dimension r m).mpr p) W nw e

#check compress_list
#check exterior_list
#check ordered_prefix
#check ordinary_symmetric_top
#check finite_approximation

end ExteriorPowers
#print axioms ExteriorPowers.DimensionPeak
#print axioms ExteriorPowers.peak_iff_dimension
#print axioms ExteriorPowers.finite_approximation
