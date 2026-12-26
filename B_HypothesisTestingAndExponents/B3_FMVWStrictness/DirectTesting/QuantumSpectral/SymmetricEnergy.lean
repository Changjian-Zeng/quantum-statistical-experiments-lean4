import QuantumSpectral.ModeWeight
import QuantumSpectral.GroupWords
import QuantumSpectral.PhaseFilter
import QuantumSpectral.Homogeneous
import QuantumSpectral.SymLift
import QuantumSpectral.WordEstimate

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality
variable {n : ℕ} {b : ℝ}

def overhead (m n : ℕ) : ℝ := ((n:ℝ)+1)^(2*m^2)

private theorem scaled_term {s a r h b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hh : 0 ≤ h) (hm : 1 ≤ s*a*h^2) (hk : a*r*h ≤ b) : a*r^2 ≤ s*b^2 := by
  have hp : 0 ≤ a*r*h := mul_nonneg (mul_nonneg ha hr) hh
  calc
    _ ≤ a*r^2*(s*a*h^2) := le_mul_of_one_le_right (by positivity) hm
    _ = s*(a*r*h)^2 := by ring
    _ ≤ s*b^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hk 2) hs

theorem symmetric_bound (X : Space (m^n)) (hx : X ∈ symSubalg m n)
    (h : ∀ Z : Space m, sq Z ≤ 1 → ‖evalWord n X Z‖ ≤ b) :
    sq X ≤ overhead m n*b^2 := by
  obtain ⟨c,e,l⟩ := group_words X hx
  let D := ((n:ℝ)+1)^(Fintype.card (Fin m × Fin m))
  have hD : 0 ≤ D := by unfold D; positivity
  have point (p : (Fin m × Fin m) → Fin (n+1)) :
      (multiplicity n p : ℝ)*‖c p‖^2 ≤ D*b^2 := by
    by_cases h0 : multiplicity n p = 0
    · rw [h0,Nat.cast_zero,zero_mul]
      positivity
    obtain ⟨z,ball,large⟩ := type_mass p (Nat.pos_of_ne_zero h0)
    have key := phase_bound (fun q => (multiplicity n q : ℂ)*c q) p z b (by
      intro w hw
      let Z : Space m := Matrix.of fun i j => w (i,j)
      have small : sq Z ≤ 1 := by
        rw [sq_letters]
        simp only [Z,of_apply,Prod.mk.eta,hw]
        exact ball
      have ok := h Z small
      rw [e] at ok
      exact ok)
    rw [norm_mul,norm_mul,Complex.norm_natCast] at key
    exact scaled_term hD (by positivity) (norm_nonneg _) (norm_nonneg _) large key
  rw [l]
  refine (Finset.sum_le_sum (s := Finset.univ) fun p _ => point p).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    overhead,D,← mul_assoc,← pow_add,two_mul,pow_two]
  ring

theorem symmetric_unique {X Y : Space (m^n)} (hx : X ∈ symSubalg m n)
    (hy : Y ∈ symSubalg m n) (eq : ∀ Z : Space m, evalWord n X Z = evalWord n Y Z) : X = Y := by
  have loss := symmetric_bound (X-Y) ((isUnitalStarSubalg_symSubalg m n).sub_mem hx hy)
    (b := 0) (by
      intro Z _
      have e := eq Z
      unfold evalWord at e ⊢
      rw [conjTranspose_sub,Matrix.sub_mul,trace_sub,e,sub_self,norm_zero])
  have lo : 0 ≤ sq (X-Y) :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (X-Y)).trace_nonneg).1
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at loss
  exact sub_eq_zero.mp (eq_zero_of_sq _ (le_antisymm loss lo))

theorem symmetric_represent (f : Space m → ℂ) (hf : Homogeneous n f) :
    ∃! X : Space (m^n), X ∈ symSubalg m n ∧ ∀ Z : Space m, f Z = evalWord n X Z := by
  obtain ⟨X,e⟩ := (homogeneous_iff f).mp hf
  obtain ⟨Y,hy,ey⟩ := sym_lift X
  exact ⟨Y,⟨hy,fun Z => (e Z).trans (ey Z).symm⟩,fun U hu =>
    symmetric_unique hu.1 hy (fun Z => (hu.2 Z).symm.trans ((e Z).trans (ey Z).symm))⟩

end QuantumSpectral
