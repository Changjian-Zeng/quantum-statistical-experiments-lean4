import SimpleFamily
import TwirlCompression
noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms TraceStates Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
variable {L : Type} {D : ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}

theorem diagonal_independent {I : Type*} [Fintype I] {E : Type} [Fintype E]
    (M : I → Sq E) {F : I → Type} (V : ∀ i, Matrix E (F i) ℂ) (a : ∀ i, F i)
    (on : ∀ i, ((V i)ᴴ * M i * V i) (a i) (a i) ≠ 0)
    (off : ∀ i j, j ≠ i → ((V i)ᴴ * M j * V i) (a i) (a i) = 0) :
    LinearIndependent ℂ M := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have e := congrArg (fun N : Sq E => ((V i)ᴴ * N * V i) (a i) (a i)) h
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.zero_apply] at e
  rw [Finset.sum_eq_single i] at e
  · exact (mul_eq_zero.mp e).resolve_right (on i)
  · intro j _ ne
    rw [off i j ne,mul_zero]
  · simp

variable {n : ℕ} {S : Finset (Packet L)} {m : Packet L → ℕ}

theorem orbit_size (h : SimpleFamily (X.tensor n) S m) :
    (∑ P ∈ S, Fintype.card P.D) ≤ (n+1)^(Fintype.card X.D ^ 2) := by
  classical
  have emb (P : ↥S) : ∃ V : Matrix (Fin n → X.D) P.val.D ℂ,
      Vᴴ*V = 1 ∧ Links (X.tensor n) P.val V := h.embed P.val P.property
  choose V iso link using emb
  let I := Σ P : ↥S, P.val.D
  let H : ∀ i : I, Sq i.1.val.D := fun i =>
    Matrix.diagonal (fun x => if x = i.2 then 1 else 0)
  let A : I → Sq (Fin n → X.D) := fun i => V i.1 * H i * (V i.1)ᴴ
  let M := fun i => twirl (A i)
  have card : Fintype.card I = ∑ P ∈ S, Fintype.card P.D := by
    unfold I
    rw [Fintype.card_sigma]
    exact Finset.sum_attach S (fun P => Fintype.card P.D)
  rw [← card]
  apply orbit_bound (M:=M) _ (fun i => twirl_fixed (A i))
  apply diagonal_independent M (F:=fun i : I => i.1.val.D) (fun i => V i.1) (fun i => i.2)
  · rintro ⟨P,a⟩
    obtain ⟨t,ht,e⟩ := twirl_self (h.simple P.val P.property) (iso P) (link P)
    change ((V P)ᴴ * twirl (V P * H ⟨P,a⟩ * (V P)ᴴ) * V P) a a ≠ 0
    rw [e]
    simp [H,ht.ne']
  · rintro ⟨P,a⟩ ⟨Q,b⟩ ne
    by_cases e : P = Q
    · subst Q
      have neq : a ≠ b := by intro eq; subst b; exact ne rfl
      obtain ⟨t,_,he⟩ := twirl_self (h.simple P.val P.property) (iso P) (link P)
      change ((V P)ᴴ * twirl (V P * H ⟨P,b⟩ * (V P)ᴴ) * V P) a a = 0
      rw [he]
      simp [H,neq]
    have d := h.disjoint P.val P.property Q.val Q.property (fun z => e (Subtype.ext z))
    have z := twirl_zero (link Q) (link P) d (H ⟨Q,b⟩)
    exact congrArg (fun N => N a a) z

end PeakForms
#print axioms PeakForms.diagonal_independent
#print axioms PeakForms.orbit_size
