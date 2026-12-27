import NxIndUniform

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open SupportCompletion CentralTargetRates SymmetricCondition Filter
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m n s g l : ℕ} {D T U Q : Type}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    {P V Y : T → Sq D} {W : T → Sq (U ⊕ Q)} {u : U} {ρ r : ℝ}
variable {J : Type} [Fintype J] [DecidableEq J]
local notation "A" => Fin m → D
local notation "E" => Space m D Unit
local notation "R" => (1:Sq Unit)

theorem ind_action (F : CPTPMap E (Space m D J)) (M : Sq D)
    (h : ∀ k, (Tens m M ⊗ₖ (1:Sq J)) * F.kraus k * (RareProj M m l ⊗ₖ R) =
      F.kraus k * (RareProj M m l ⊗ₖ R))
    (X : Sq A) (hx : LinearMap.range X.mulVecLin ≤ rareSpace M m l) :
    ManySpace m J M * F.apply (X ⊗ₖ R) = F.apply (X ⊗ₖ R) := by
  obtain ⟨_,he,hr⟩ := ortho_spec (rareSpace M m l)
  have hf : RareProj M m l * X = X := projection_mul_of_le he (hx.trans hr.ge)
  apply zero_action
  intro k
  have hh := congrArg (· * (X ⊗ₖ R)) (h k)
  dsimp only at hh
  rw [Matrix.mul_assoc _ (_ ⊗ₖ _),Matrix.mul_assoc _ (_ ⊗ₖ _),
    ← mul_kronecker_mul,hf,Matrix.mul_one] at hh
  exact hh

theorem ind_fills (h : RotAt u W m l g) :
    ∃ F : CPTPMap (Space m (U ⊕ Q) Unit) (Space m (U ⊕ Q) (Register m l Q)),
      KrausDegree g F.toCPMap ∧ keepsCode u F ∧ ∀ i, fills (W i) F := by
  obtain ⟨F,hg,hf,hc⟩ := h
  exact ⟨F,hg,hc,fun i => ind_action F _ (hf i)⟩

theorem ind_tape (h : PlainAt V m l g) :
    ∃ F : CPTPMap E E, KrausDegree g F.toCPMap ∧
      ∀ i, goodAt l (V i) (SuperMat m D Unit Unit F.toLinearMap) := by
  obtain ⟨F,hg,hf⟩ := h
  let e := Equiv.prodUnique A Unit
  let G := relabel e e F
  refine ⟨G,(degree_side _).mpr (fun k _ _ => hg k),fun i X hx => ?_⟩
  rw [action_recover]
  apply ind_action G (V i) _ X hx
  intro k
  change (Tens m (V i) ⊗ₖ R) * (F.kraus k).submatrix e e * (RareProj (V i) m l ⊗ₖ R) =
    (F.kraus k).submatrix e e * (RareProj (V i) m l ⊗ₖ R)
  rw [high_unit,high_unit,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv]
  exact congrArg (fun M : Sq A => M.submatrix e e) (hf i k)

theorem IndPlain.shared (h : IndPlain V) : SharedSmall V := by
  intro ρ hr
  obtain ⟨δ,hd,hw⟩ := h ρ hr
  refine ⟨δ,hd,?_⟩
  filter_upwards [hw] with m hm
  intro l hl
  obtain ⟨F,hg,hf⟩ := ind_tape (hm l hl)
  exact ⟨_,F,Nat.floor_le (by positivity),hg,hf⟩

end NoncommutingTargetRates
