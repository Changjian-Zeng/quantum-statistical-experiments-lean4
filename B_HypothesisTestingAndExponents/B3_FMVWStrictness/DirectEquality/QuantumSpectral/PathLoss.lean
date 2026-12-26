import QuantumSpectral.WordEstimate
import QuantumSpectral.FiniteShift
import QuantumSpectral.ThickBall
import QuantumSpectral.Achieved
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}

abbrev leftDomain (S : Set (Space m)) := ⋃ P ∈ S, ballLeft P
abbrev rightDomain (R : Set (Space m)) := ⋃ Q ∈ R, ballRight Q
def leftWords (S : Set (Space m)) (n : ℕ) :=
  (fun P => matTensorPow (P * Pᴴ) n) '' S
def rightWords (R : Set (Space m)) (n : ℕ) :=
  (fun Q => matTensorPow (Qᴴ * Q) n) '' R

theorem word_continuous (n : ℕ) :
    Continuous (fun Z : Space m => matTensorPow Z n) := by
  apply continuous_matrix
  exact fun i j => (poly_pow_entry n i j).cont

theorem words_loss (ns : S.Nonempty) (ks : IsCompact S) (nr : R.Nonempty) (kr : IsCompact R)
    (n : ℕ) : Allows (leftWords S n) (rightWords R n) (loss (leftWords S n) (rightWords R n)) := by
  exact allows_loss (ns.image _) (ks.image ((word_continuous n).comp
    (continuous_id.mul continuous_id.matrix_conjTranspose))) (nr.image _)
    (kr.image ((word_continuous n).comp (continuous_id.matrix_conjTranspose.mul continuous_id)))

theorem positive_left (S : Set (Space m)) (n : ℕ) : IsPositiveFamily (leftWords S n) := by
  rintro _ ⟨P,_,rfl⟩
  dsimp only
  rw [word_mul,← word_adj]
  exact posSemidef_self_mul_conjTranspose _

theorem positive_right (R : Set (Space m)) (n : ℕ) : IsPositiveFamily (rightWords R n) := by
  rintro _ ⟨Q,_,rfl⟩
  dsimp only
  rw [word_mul,← word_adj]
  exact posSemidef_conjTranspose_mul_self _

theorem test_poly (ns : S.Nonempty) (nr : R.Nonempty)
    (h : Allows (leftWords S n) (rightWords R n) c) :
    0 ≤ c ∧ ∃ f g : Space m → ℂ, Poly f ∧ Poly g ∧
      (∀ Z, f Z + g Z = Z.trace ^ n) ∧
      (∀ Z ∈ leftDomain S, ‖f Z‖ ≤ Real.sqrt c) ∧
      (∀ Z ∈ rightDomain R, ‖g Z‖ ≤ Real.sqrt c) := by
  obtain ⟨X,Y,e,l,r⟩ := to_rows (positive_left S n) (positive_right R n)
    (ns.image _) (nr.image _) h
  obtain ⟨H,hH⟩ := (show (leftWords S n).Nonempty from ns.image _)
  have non := (Complex.nonneg_iff.mp (((positive_left S n) _ hH).conjTranspose_mul_mul_same X).trace_nonneg).1
  refine ⟨non.trans (l H hH),evalWord n X,evalWord n Y, poly_eval n X,poly_eval n Y,
    eval_total n e,?_,?_⟩
  · intro Z hz
    obtain ⟨P,hp,u⟩ := mem_iUnion₂.mp hz
    exact Real.le_sqrt_of_sq_le ((eval_left X P Z u).trans (l _ ⟨P,hp,rfl⟩))
  · intro Z hz
    obtain ⟨Q,hq,u⟩ := mem_iUnion₂.mp hz
    exact Real.le_sqrt_of_sq_le ((eval_right Y Q Z u).trans (r _ ⟨Q,hq,rfl⟩))

theorem path_necessary (ks : IsCompact S) (kr : IsCompact R)
    (us : ∀ P ∈ S, IsUnit P) (ur : ∀ Q ∈ R, IsUnit Q)
    (p : SlicePath (leftDomain S) (rightDomain R) t) (ht : 0 ≤ t)
    (ha : 0 < a) (ha' : a < 1) :
    ∃ N : ℕ, ∀ n : ℕ, ∀ c : ℝ, Allows (leftWords S n) (rightWords R n) c →
      (a*t)^n ≤ (2*N+2)*Real.sqrt c := by
  obtain ⟨W,hw,l⟩ := thick_left ks us ha ha'
  obtain ⟨V,hv,r⟩ := thick_right kr ur ha ha'
  obtain ⟨N,k⟩ := path_polynomial p ht ha.le (Filter.inter_mem hw hv)
    (fun Z z D h => l Z z D h.1) (fun Z z D h => r Z z D h.2)
  obtain ⟨_,hx,_,hy,_⟩ := p
  obtain ⟨P,hp,_⟩ := mem_iUnion₂.mp hx
  obtain ⟨Q,hq,_⟩ := mem_iUnion₂.mp hy
  refine ⟨N,fun n c h => ?_⟩
  obtain ⟨_,f,g,hf,_,su,cf,cg⟩ := test_poly ⟨P,hp⟩ ⟨Q,hq⟩ h
  exact k n f g _ (Real.sqrt_nonneg _) hf su cf cg

end QuantumSpectral
