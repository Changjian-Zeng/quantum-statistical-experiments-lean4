import NxZeroInduction
import NxDegreeState
import NxSafe

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition
open NonorthogonalBalancing SupportCompletion CentralTargetRates Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {m l b g s t K : ℕ} {D T I J : Type}
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P Y : T → Sq D} {μ ρ α r δ τ : ℝ}
local notation "W" => Fin m → D
local notation "Side" => Fin b → D
local notation "E" => Space m D Unit
local notation "R" => (1:Sq Unit)

theorem zero_kraus (F : CPTPMap I J) {A : Sq I} (ha : A.PosSemidef)
    {P : Sq J} (hp : P * F.apply A = F.apply A) (k : Fin F.krausLen) :
    P * F.kraus k * A = F.kraus k * A := by
  obtain ⟨V,hV⟩ := zero_factor F ha k
  rw [Matrix.mul_assoc,hV,← Matrix.mul_assoc,hp]

theorem zero_rare_psd (P : Sq D) (m l : ℕ) :
    (RareProj P m l).PosSemidef := by
  obtain ⟨he,hi,_⟩ := ortho_spec (rareSpace P m l)
  have hh := posSemidef_conjTranspose_mul_self (RareProj P m l)
  rw [he,hi] at hh
  exact hh

def zeroUnit (A : Type) : A ≃ (A × Unit) :=
  ⟨fun a => (a,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩

def zeroSide (D : Type) : (Fin 0 → D) ≃ Unit :=
  ⟨fun _ => (),fun _ => Fin.elim0,fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩

omit [Fintype D] [DecidableEq D] in
theorem zero_view (X : Sq W) (Y : Sq D) :
    let e := Equiv.prodCongr (Equiv.refl W) (zeroSide D)
    (X ⊗ₖ R).submatrix e e = X ⊗ₖ Tens 0 Y := by
  intro e
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [e,zeroSide]

theorem zero_relabel (F : CPTPMap E E) (hg : KrausDegree g F.toCPMap)
    (hf : ∀ i, goodAt l (P i) (SuperMat m D Unit Unit F.toLinearMap)) (Y : T → Sq D) :
    SuppliedAt P Y m l 0 g := by
  let e := Equiv.prodCongr (Equiv.refl W) (zeroSide D)
  let G := relabel e (zeroUnit W) F
  have hG : krausDegree g G.toCPMap := fun k _ => (degree_side _).mp hg k () ()
  refine supplied_cut G hG ?_
  intro k i
  have hr := (ortho_spec (rareSpace (P i) m l)).2.2.le
  have hh := hf i (RareProj (P i) m l) hr
  rw [action_recover] at hh
  change ManySpace m Unit (P i) * F.apply _ = F.apply _ at hh
  have hk := zero_kraus F ((zero_rare_psd (P i) m l).kronecker Matrix.PosSemidef.one) hh k
  let u := zeroUnit W
  let A := RareProj (P i) m l ⊗ₖ R
  have he : (ManySpace m Unit (P i)).submatrix u u = Tens m (P i) := by
    ext; simp [u,zeroUnit,tensorPowerMat_apply]
  rw [← he,← zero_view]
  change (ManySpace m Unit (P i)).submatrix u u * (F.kraus k).submatrix u e *
    A.submatrix e e = (F.kraus k).submatrix u e * A.submatrix e e
  rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv]
  exact congrArg (fun M : Sq E => M.submatrix u e) hk

end NoncommutingTargetRates
