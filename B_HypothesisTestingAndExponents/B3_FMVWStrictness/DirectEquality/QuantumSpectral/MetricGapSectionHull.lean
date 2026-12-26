import QuantumSpectral.MetricGapSection

/-! Polynomial transport and the two maps between a Gram slice and its cross blocks. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {A P J : Space m} {f : ℝ} {T E : Set (Space m)}

def MatrixPoly (F : Space m → Space n) : Prop :=
  ∀ i j, Poly (fun X => F X i j)

namespace MatrixPoly
variable {F G : Space m → Space n}

theorem id : MatrixPoly (fun X : Space m => X) := fun i j => Poly.entry i j

theorem const (C : Space n) : MatrixPoly (fun _ : Space m => C) :=
  fun i j => Poly.const (C i j)

theorem add (hf : MatrixPoly F) (hg : MatrixPoly G) :
    MatrixPoly (fun X => F X + G X) :=
  fun i j => (hf i j).add (hg i j)

theorem mul (hf : MatrixPoly F) (hg : MatrixPoly G) :
    MatrixPoly (fun X => F X * G X) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply poly_sum
  exact fun k => (hf i k).mul (hg k j)

theorem smul (hf : MatrixPoly F) (a : ℝ) :
    MatrixPoly (fun X => a • F X) := by
  intro i j
  simp only [Matrix.smul_apply, Complex.real_smul]
  exact (Poly.const _).mul (hf i j)

theorem pull (hf : MatrixPoly F) {p : Space n → ℂ} (hp : Poly p) :
    Poly (fun X => p (F X)) := by
  induction hp with
  | const c => exact Poly.const c
  | entry i j => exact hf i j
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

theorem hull_map (hf : MatrixPoly F) {S : Set (Space m)} {U : Set (Space n)} {X : Space m}
    (hs : ∀ Z ∈ S, F Z ∈ U) (hx : X ∈ hull S) : F X ∈ hull U := by
  intro p hp b hb
  exact hx _ (hf.pull hp) b (fun Z hz => hb _ (hs Z hz))

end MatrixPoly

def crossSet (A P : Space m) (T : Set (Space m)) (f : ℝ) : Set (Space m) :=
  {B | ∃ σ ∈ T, P*σ*P = f^2 • A ∧ B = (1-P)*σ*P}

theorem cross_reverse (s : RootSection A P J) (ha : A.PosSemidef)
    (ht : ∀ σ ∈ T, σ.PosSemidef) (hf : 0 < f) (h : 0 ∈ hull (crossSet A P T f)) :
    f • CFC.sqrt A ∈ hull (gramSet T) := by
  let F (B : Space m) := f • CFC.sqrt A + f⁻¹ • (B*J)
  have hp : MatrixPoly F :=
    (MatrixPoly.const _).add ((MatrixPoly.id.mul (MatrixPoly.const J)).smul _)
  have hw : ∀ B ∈ crossSet A P T f, F B ∈ gramSet T := by
    rintro _ ⟨σ,hσ,hc,rfl⟩
    exact ⟨σ,hσ,section_lift s ha (ht σ hσ) hf hc⟩
  simpa only [F, Matrix.zero_mul, smul_zero, add_zero] using hp.hull_map hw h

theorem cross_forward (s : RootSection A P J) (h : f • CFC.sqrt A ∈ hull E)
    (he : ∀ Y ∈ E, (1-P)*Y*P*(f • CFC.sqrt A) ∈ crossSet A P T f) :
    0 ∈ hull (crossSet A P T f) := by
  let F (Y : Space m) := (1-P)*Y*P*(f • CFC.sqrt A)
  have hp : MatrixPoly F :=
    (((MatrixPoly.const _).mul MatrixPoly.id).mul (MatrixPoly.const _)).mul (MatrixPoly.const _)
  have hz : F (f • CFC.sqrt A) = 0 := by
    unfold F
    simp only [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, s.pr, sub_self,
      Matrix.zero_mul, smul_zero]
  exact hz ▸ hp.hull_map he h

end QuantumSpectral

#print axioms QuantumSpectral.MatrixPoly
#print axioms QuantumSpectral.MatrixPoly.id
#print axioms QuantumSpectral.MatrixPoly.const
#print axioms QuantumSpectral.MatrixPoly.add
#print axioms QuantumSpectral.MatrixPoly.mul
#print axioms QuantumSpectral.MatrixPoly.smul
#print axioms QuantumSpectral.MatrixPoly.pull
#print axioms QuantumSpectral.MatrixPoly.hull_map
#print axioms QuantumSpectral.crossSet
#print axioms QuantumSpectral.cross_reverse
#print axioms QuantumSpectral.cross_forward
