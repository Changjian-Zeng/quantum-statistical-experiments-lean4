import ScRay

namespace SymmetricCondition
open Finset MvPolynomial
variable {I : Type}

theorem ray_span_le {T : Type} [Fintype I] (P : T → Matrix I I ℂ) (s : Finset T)
    (n : ℕ) (E : Matrix (Fin n → I) (Fin n → I) ℂ)
    (hspan : E ∈ Submodule.span ℂ {M | ∃ A : Matrix I I ℂ,
      (∃ i ∈ s, P i * A = A) ∧ Tens n A = M})
    (hE : ∀ x y, ‖E x y‖ ≤ 1) (a : (Fin n → I) → ℂ) (c : Fin n → I)
    (q : MvPolynomial (I × I) ℂ)
    (hφ : ∀ i ∈ s, LeftAct (P i) q = LeftAct (P i) (TestPoly a c)) :
    ‖∑ x, a x * E x c‖ ≤ Mass (Scale 1) q := by
  obtain ⟨L,hL,hb⟩ := ray_functional n q
  suffices he : L E = ∑ x, a x * E x c by rw [← he]; exact hb E hE
  clear hE hb
  induction hspan using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨A,⟨i,hi,he⟩,rfl⟩ := hM
    have hr := act_ray (P i) A
    rw [he] at hr
    rw [hL,← ray_test]
    have hh : Ray A q = Ray A (TestPoly a c) := by
      conv_lhs => rw [← hr,AlgHom.comp_apply,hφ i hi]
      exact DFunLike.congr_fun hr _
    rw [hh]
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy,mul_add,sum_add_distrib]
  | smul r x _ hx =>
    rw [map_smul,hx,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by rw [Matrix.smul_apply,smul_eq_mul,mul_left_comm]

end SymmetricCondition
