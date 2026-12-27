import NobBalLegal

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T E F S D B : Type} [Fintype E] [Fintype S] [DecidableEq S]
    [Fintype D] [DecidableEq D] {m : ℕ}

def balOrd (Y E B S : Type) : Y × E × B × S ≃ E × (Y × B) × S where
  toFun p := (p.2.1,(p.1,p.2.2.1),p.2.2.2)
  invFun p := (p.2.1.1,p.1,p.2.1.2,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def balSpace [Fintype B] (m g : ℕ) (P : T → Sq D) (A : T → Sq E)
    (Z : T → Sq ((Fin m → D) × B)) (Q : T → Sq S) :
    Submodule ℂ (Matrix (Fin m → D) (E × ((Fin m → D) × B) × S) ℂ) where
  carrier := {K | slotDegree g (K.submatrix id (balOrd _ _ _ _)) ∧
    ∀ i, Tens m (P i) * K * (A i ⊗ₖ (Z i ⊗ₖ Q i)) = K * (A i ⊗ₖ (Z i ⊗ₖ Q i))}
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨fun t => ?_,fun i => ?_⟩
    · exact (degreeSpace _ _ _).add_mem (ha t) (hb t)
    rw [Matrix.mul_add,Matrix.add_mul,ha',hb',Matrix.add_mul]
  zero_mem' := by
    refine ⟨fun _ => ?_,by simp⟩
    exact (degreeSpace D m g).zero_mem
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    refine ⟨fun t => ?_,fun i => ?_⟩
    · exact (degreeSpace _ _ _).smul_mem c (ha t)
    rw [Matrix.mul_smul,Matrix.smul_mul,ha',Matrix.smul_mul]

omit [Fintype E] in
theorem bal_wire_degree [Nonempty D] (U : Matrix F E ℂ) (f : F)
    {W : Matrix (Fin m → D) ((Fin m → D) × B) ℂ}
    {R : Matrix (Fin m → D) ((Fin m → D) × S) ℂ}
    {g : ℕ} (hw : slotDegree g W) (hr : slotDegree (2*g) R) :
    slotDegree (3*g) ((balWire U f (R * (W ⊗ₖ (1:Sq S)))).submatrix id (balOrd _ _ _ _)) := by
  rintro ⟨e,b,s⟩
  have h : ((balWire U f (R * (W ⊗ₖ (1:Sq S)))).submatrix id
      (balOrd _ _ _ _)).submatrix id (fun x => (x,e,b,s)) =
      U f e • (R.submatrix id (fun x => (x,s)) * W.submatrix id (fun x => (x,b))) := by
    ext x y
    simp [balOrd,balWire,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
      Matrix.one_apply]
  rw [h,show 3*g = 2*g+g by omega]
  exact (degreeSpace D m _).smul_mem _ (degree_mul (hr s) (hw b))

end NonorthogonalBalancing
