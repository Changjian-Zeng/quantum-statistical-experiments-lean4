import NxHighSplit
import NcFloorNorm

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m n s g l : ℕ} {D T I J : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {P : Sq D} {V : T → Sq D} {μ η : ℝ}
variable {S : Finset (Fin m)}
local notation "Y" => Fin n → D
local notation "Z" => Fin s → D
local notation "W" => Fin m → D

omit [Fintype D] in
theorem HighSplit.embed (u : HighSplit S s n) {E : Sq W} (hE : SlotsOn S E) :
    ∃ H : Sq Z, E = (H ⊗ₖ (1:Sq Y)).submatrix (u.word D) (u.word D) := by
  obtain ⟨A,rfl⟩ := (degree_slots _ _).mp hE
  choose j hj using fun a : ↥S => u.reach a.val a.property
  refine ⟨Matrix.of fun a b => A (a ∘ j) (b ∘ j),?_⟩
  ext x y
  have hh : (∀ i ∉ S, x i = y i) ↔ x ∘ u.rest = y ∘ u.rest := by
    constructor
    · intro h
      exact funext fun i => h _ (u.right i)
    intro h i hi
    obtain ⟨k,rfl⟩ := u.other _ hi
    exact congrFun h k
  have hx (x : W) : (x ∘ u.sel) ∘ j = fun i : ↥S => x i.val := by
    funext a
    exact congrArg x (hj a)
  change slotEmbed S A x y =
    A ((x ∘ u.sel) ∘ j) ((y ∘ u.sel) ∘ j) * (1:Sq Y) (x ∘ u.rest) (y ∘ u.rest)
  simp only [slotEmbed,of_apply,hh,hx,Matrix.one_apply,mul_ite,mul_one,mul_zero]

omit [Fintype D] in
theorem HighSplit.truncate (u : HighSplit S s n) (z : Y) (H : Sq Z) :
    let p := fun a : Z => (u.word D).symm (a,z)
    ((H ⊗ₖ (1:Sq Y)).submatrix (u.word D) (u.word D)).submatrix p p = H := by
  ext x y
  simp

theorem HighSplit.norm [Nonempty D] (u : HighSplit S s n) (H : Sq Z) :
    ‖H‖ ≤ ‖(H ⊗ₖ (1:Sq Y)).submatrix (u.word D) (u.word D)‖ := by
  let E := (H ⊗ₖ (1:Sq Y)).submatrix (u.word D) (u.word D)
  let z := Classical.arbitrary (Fin n → D)
  let p := fun a : Z => (u.word D).symm (a,z)
  have hp : Function.Injective p := (u.word D).symm.injective.comp
    (fun _ _ h => congrArg Prod.fst h)
  have he : Eᴴ*E = ((Hᴴ*H) ⊗ₖ (1:Sq Y)).submatrix (u.word D) (u.word D) := by
    unfold E
    rw [conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker,
      conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  have hh := (Matrix.le_iff.mp ((floor_order_norm E (norm_nonneg E)).mp le_rfl)).submatrix p
  rw [he,submatrix_sub,Pi.sub_apply,Pi.sub_apply,submatrix_smul,Pi.smul_apply,Pi.smul_apply,
    submatrix_one p hp,u.truncate z (Hᴴ*H)] at hh
  exact (floor_order_norm H (norm_nonneg E)).mpr (Matrix.le_iff.mpr hh)

theorem HighSplit.test [Nonempty D] (u : HighSplit S s n) {E : Sq W} (hE : SlotsOn S E)
    (ha : Eᴴ = E) (hd : ‖E-1‖ ≤ η) :
    ∃ H : Sq Z, E = (H ⊗ₖ (1:Sq Y)).submatrix (u.word D) (u.word D) ∧
      Hᴴ = H ∧ ‖H-1‖ ≤ η := by
  obtain ⟨H,rfl⟩ := u.embed hE
  refine ⟨H,rfl,?_,(u.norm (H-1)).trans ?_⟩
  · rw [conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one] at ha
    let z := Classical.arbitrary (Fin n → D)
    exact (u.truncate z Hᴴ).symm.trans ((congrArg (fun E : Sq W =>
      E.submatrix (fun a : Z => (u.word D).symm (a,z)) (fun a : Z => (u.word D).symm (a,z))) ha).trans
        (u.truncate z H))
  have ht : (H-1) ⊗ₖ (1:Sq Y) = (H ⊗ₖ (1:Sq Y)) - 1 := by
    rw [← one_kronecker_one (m:=Fin s → D) (n:=Fin n → D)]
    ext a b
    simp only [kroneckerMap_apply,Matrix.sub_apply,sub_mul]
  rwa [ht,submatrix_sub,Pi.sub_apply,Pi.sub_apply,submatrix_one_equiv]

end NoncommutingTargetRates
