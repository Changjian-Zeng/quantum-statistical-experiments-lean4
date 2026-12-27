import SpcSideForm

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B J I T G : Type} [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] [Fintype G]

theorem side_single (E : T → Sq J) (Z : T → Sq B) (U V : Sq B)
    (x y : J → ℂ) (hp : star x ⬝ᵥ y = 1)
    (hu : ∀ i, U * Z i = 0 ∨ E i *ᵥ x = x) (hv : ∀ i, V * Z i = 0 ∨ E i *ᵥ y = y)
    (F : Sq I) (hf : 0 ≤ F) {δ : ℝ} (hd : 0 ≤ δ)
    (hl : δ ≤ 1/2) (he : ‖1-F‖ ≤ δ) :
    ∃ R : CPMap (B × I) J,
      R.krausSum = ((2*δ:ℝ) • sideDiag U V x y) ⊗ₖ F +
        ((1/2:ℝ) • (Uᴴ * V + Vᴴ * U)) ⊗ₖ (1-F) ∧
      ∀ i X, E i * R.apply (Z i ⊗ₖ X) = R.apply (Z i ⊗ₖ X) := by
  obtain ⟨P,N,hP,hN,hp',hn'⟩ := side_signs E Z U V x y hp hu hv
  obtain ⟨ha,hb⟩ := side_weights F hf hd hl he
  obtain ⟨A,hA,ha'⟩ := trim_aux P _ ha
  obtain ⟨C,hC,hc'⟩ := trim_aux N _ hb
  obtain ⟨R,hR,hr⟩ := trim_collect A (fun _ : Unit => C)
  refine ⟨R,?_,?_⟩
  · rw [hR,Fintype.sum_unique,hA,hC,hP,hN]
    exact side_join F _ _ δ
  intro i X
  rw [hr,Fintype.sum_unique,ha',hc',Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,hp',hn']

def sideMass (U V : G → Sq B) (x y : G → J → ℂ) (δ : ℝ) :=
  ((2*δ:ℝ):ℂ) • ∑ a, sideDiag (U a) (V a) (x a) (y a)

omit [DecidableEq B] [DecidableEq J] in
theorem side_mass_pos (U V : G → Sq B) (x y : G → J → ℂ) {δ : ℝ} (hd : 0 ≤ δ) :
    0 ≤ sideMass U V x y δ := by
  rw [sideMass, Complex.coe_smul]
  exact smul_nonneg (by positivity : 0 ≤ 2*δ) (Finset.sum_nonneg fun _ _ => side_diag_pos _ _ _ _)

omit [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] in
theorem side_tensor_sum (U : G → Sq B) (F : Sq I) :
    (∑ a, U a) ⊗ₖ F = ∑ a, U a ⊗ₖ F := by
  ext i j
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

theorem side_aux (E : T → Sq J) (Z : T → Sq B) (U V : G → Sq B)
    (x y : G → J → ℂ) (hs : ∑ a, (U a)ᴴ * V a = 1)
    (hp : ∀ a, star (x a) ⬝ᵥ y a = 1)
    (hu : ∀ a i, U a * Z i = 0 ∨ E i *ᵥ x a = x a)
    (hv : ∀ a i, V a * Z i = 0 ∨ E i *ᵥ y a = y a)
    (F : Sq I) (hf : 0 ≤ F) {δ : ℝ} (hd : 0 ≤ δ)
    (hl : δ ≤ 1/2) (he : ‖1-F‖ ≤ δ) :
    ∃ R : CPMap (B × I) J,
      R.krausSum = sideMass U V x y δ ⊗ₖ F + (1:Sq B) ⊗ₖ (1-F) ∧
      ∀ i X, E i * R.apply (Z i ⊗ₖ X) = R.apply (Z i ⊗ₖ X) := by
  choose A hA ha using fun a => side_single E Z (U a) (V a) (x a) (y a)
    (hp a) (hu a) (hv a) F hf hd hl he
  obtain ⟨R,hR,hr⟩ := trim_gather A
  refine ⟨R,?_,?_⟩
  · have hs' := congrArg Matrix.conjTranspose hs
    simp only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_one] at hs'
    rw [hR]
    simp only [hA,Finset.sum_add_distrib,← side_tensor_sum,← Finset.smul_sum,
      hs,hs',sideMass,Complex.coe_smul]
    rw [show (1/2:ℝ) • ((1:Sq B)+1) = 1 by module]
  intro i X
  simp only [hr,Matrix.mul_sum,ha]

theorem side_main (M : CPMap I J) (R : Sq B) (hr : 0 ≤ R) :
    ∃ Q : CPMap (B × I) J, Q.krausSum = R ⊗ₖ M.krausSum ∧
      ∀ Z X, Q.apply (Z ⊗ₖ X) = (R*Z).trace • M.apply X := by
  obtain ⟨Q,hQ,hq⟩ := trim_aux M R hr
  obtain ⟨A,hA,ha⟩ := trim_swap Q _ _ hQ
  exact ⟨A,hA,fun Z X => by rw [ha,hq]⟩

end SupportCompletion
