import OrbitBound

noncomputable section
namespace PeakForms
open Matrix QuantumCommon QCert BlockDiagMemory CongruentForms
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def orbitPerm (D : Type) [DecidableEq D] (σ : Equiv.Perm (Fin n)) : Sq (Fin n → D) :=
  (1 : Sq (Fin n → D)).submatrix (fun x => x ∘ σ) id

theorem orbitPerm_one (D : Type) [DecidableEq D] (n : ℕ) :
    orbitPerm D (1 : Equiv.Perm (Fin n)) = 1 := by
  rfl

theorem orbitPerm_left (X : Sq (Fin n → D)) (σ : Equiv.Perm (Fin n)) (x y : Fin n → D) :
    (orbitPerm D σ * X) x y = X (x ∘ σ) y := by
  simp [Matrix.mul_apply,orbitPerm,Matrix.one_apply]

theorem orbitPerm_right (X : Sq (Fin n → D)) (σ : Equiv.Perm (Fin n)) (x y : Fin n → D) :
    (X * (orbitPerm D σ)ᴴ) x y = X x (y ∘ σ) := by
  simp [Matrix.mul_apply,orbitPerm,Matrix.one_apply]

theorem orbitPerm_apply (X : Sq (Fin n → D)) (σ : Equiv.Perm (Fin n)) (x y : Fin n → D) :
    (orbitPerm D σ * X * (orbitPerm D σ)ᴴ) x y = X (x ∘ σ) (y ∘ σ) := by
  rw [orbitPerm_right,orbitPerm_left]

theorem orbitPerm_unitary (D : Type) [Fintype D] [DecidableEq D] (σ : Equiv.Perm (Fin n)) :
    (orbitPerm D σ)ᴴ * orbitPerm D σ = 1 ∧ orbitPerm D σ * (orbitPerm D σ)ᴴ = 1 := by
  have h : orbitPerm D σ * (orbitPerm D σ)ᴴ = 1 := by
    ext x y : 1
    have e : x ∘ σ = y ∘ σ ↔ x = y :=
      (Equiv.arrowCongr σ.symm (Equiv.refl D)).injective.eq_iff
    rw [orbitPerm_right]
    simp [orbitPerm,Matrix.one_apply,e]
  exact ⟨mul_eq_one_comm.mp h,h⟩

theorem orbitPerm_commute (X : Sq (Fin n → D)) (σ : Equiv.Perm (Fin n)) :
    orbitPerm D σ * X = X * orbitPerm D σ ↔ ∀ x y, X (x ∘ σ) (y ∘ σ) = X x y := by
  constructor
  · intro h x y
    rw [← orbitPerm_apply X σ x y,h,Matrix.mul_assoc,(orbitPerm_unitary D σ).2,Matrix.mul_one]
  · intro h
    have e : orbitPerm D σ * X * (orbitPerm D σ)ᴴ = X := by
      ext x y : 1
      rw [orbitPerm_apply,h]
    conv_rhs => lhs; rw [← e]
    rw [Matrix.mul_assoc _ (orbitPerm D σ)ᴴ,(orbitPerm_unitary D σ).1,Matrix.mul_one]

theorem orbitPerm_tensor (X : Sq D) (σ : Equiv.Perm (Fin n)) :
    orbitPerm D σ * tensorPowerMat X n = tensorPowerMat X n * orbitPerm D σ := by
  apply (orbitPerm_commute _ _).mpr
  intro x y
  exact Equiv.prod_comp σ (fun i => X (x i) (y i))

def twirl (X : Sq (Fin n → D)) : Sq (Fin n → D) :=
  Matrix.of fun x y => ∑ σ : Equiv.Perm (Fin n), X (x ∘ σ) (y ∘ σ)

omit [Fintype D] [DecidableEq D] in
theorem twirl_fixed (X : Sq (Fin n → D)) (σ : Equiv.Perm (Fin n)) (x y : Fin n → D) :
    twirl X (x ∘ σ) (y ∘ σ) = twirl X x y := by
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) => X (x ∘ τ) (y ∘ τ))

theorem twirl_eq (X : Sq (Fin n → D)) :
    twirl X = ∑ σ : Equiv.Perm (Fin n), orbitPerm D σ * X * (orbitPerm D σ)ᴴ := by
  ext x y : 1
  simp only [twirl,Matrix.of_apply,Matrix.sum_apply,orbitPerm_apply]

theorem twirl_commute (X : Sq (Fin n → D)) (σ : Equiv.Perm (Fin n)) :
    orbitPerm D σ * twirl X = twirl X * orbitPerm D σ :=
  (orbitPerm_commute _ _).mpr (twirl_fixed X σ)

end PeakForms
#print axioms PeakForms.orbitPerm
#print axioms PeakForms.orbitPerm_one
#print axioms PeakForms.orbitPerm_left
#print axioms PeakForms.orbitPerm_right
#print axioms PeakForms.orbitPerm_apply
#print axioms PeakForms.orbitPerm_unitary
#print axioms PeakForms.orbitPerm_commute
#print axioms PeakForms.orbitPerm_tensor
#print axioms PeakForms.twirl
#print axioms PeakForms.twirl_fixed
#print axioms PeakForms.twirl_eq
#print axioms PeakForms.twirl_commute
