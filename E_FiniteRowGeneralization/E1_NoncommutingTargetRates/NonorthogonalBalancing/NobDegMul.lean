import NobDegCut

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem degree_mul [Nonempty D] {p q : ℕ} {A B : Sq (Fin m → D)}
    (ha : A ∈ degreeSpace D m p) (hb : B ∈ degreeSpace D m q) :
    A * B ∈ degreeSpace D m (p + q) := by
  obtain ⟨z⟩ := ‹Nonempty D›
  unfold degreeSpace at ha hb
  induction ha,hb using Submodule.span_induction₂ with
  | mem_mem A B ha hb =>
    obtain ⟨s,hs,A,rfl⟩ := ha
    obtain ⟨t,ht,B,rfl⟩ := hb
    rw [← slotCut_fix z (Finset.subset_union_left (s₂ := t)) A,
        ← slotCut_fix z (Finset.subset_union_right (s₁ := s)) B]
    unfold slotCut
    rw [← slotEmbed_mul]
    exact slotEmbed_mem _ ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)) _
  | zero_left | zero_right => simp
  | add_left x y z _ _ _ hx hy =>
    rw [Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hy hz =>
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hy hz
  | smul_left a x y _ _ h =>
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ a h
  | smul_right a x y _ _ h =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ a h

omit [Fintype D] in
theorem degree_star {p : ℕ} {A : Sq (Fin m → D)} (ha : A ∈ degreeSpace D m p) :
    Aᴴ ∈ degreeSpace D m p := by
  unfold degreeSpace at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,A,rfl⟩ := hx
    rw [← slotEmbed_star]
    exact slotEmbed_mem s hs _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [conjTranspose_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ h =>
    rw [conjTranspose_smul]
    exact Submodule.smul_mem _ _ h

theorem slotDegree_mul [Nonempty D] {B : Type} [Fintype B] {g : ℕ}
    {K L : Matrix (Fin m → D) ((Fin m → D) × B) ℂ}
    (ha : slotDegree g K) (hb : slotDegree g L) :
    K * Lᴴ ∈ degreeSpace D m (2*g) := by
  have e : K * Lᴴ = ∑ b : B, K.submatrix id (fun x => (x,b)) *
      (L.submatrix id (fun x => (x,b)))ᴴ := by
    ext x y
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
      Matrix.sum_apply,submatrix_apply,id_eq]
    rw [Finset.sum_comm]
  rw [e,two_mul]
  exact Submodule.sum_mem _ (fun b _ => degree_mul (ha b) (degree_star (hb b)))

end NonorthogonalBalancing
