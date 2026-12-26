import TiltTrial

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


variable {I O H G R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype R]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {A B : Matrix H H ℂ}
    {D E : Matrix G G ℂ} {s C : ℝ} {h : R → ℝ}


def Supports (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (A B : Matrix H H ℂ)
    (h : R → ℝ) (s C : ℝ) :=
  Trial (X ⊗ₖ A) (Y ⊗ₖ B) (A ⊗ₖ U) (B ⊗ₖ V) h s C

def turn (I H G : Type) : (H × G) × I ≃ (H × I) × G :=
  ⟨fun z => ((z.1.1,z.2),z.1.2),fun z => ((z.1.1,z.2),z.1.2),fun _ => rfl,fun _ => rfl⟩

omit [DecidableEq O] in
theorem Supports.more (p : Supports X Y U V A B h s C) (a : D.PosSemidef) (b : E.PosSemidef) :
    Supports X Y U V (A ⊗ₖ D) (B ⊗ₖ E) h s C := by
  let e := (Equiv.prodAssoc I H G).symm
  let f := turn O H G
  have l (Z : Matrix I I ℂ) (T : Matrix H H ℂ) (M : Matrix G G ℂ) :
      ((Z ⊗ₖ T) ⊗ₖ M).submatrix e e = Z ⊗ₖ (T ⊗ₖ M) := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    exact mul_assoc _ _ _
  have r (Z : Matrix O O ℂ) (T : Matrix H H ℂ) (M : Matrix G G ℂ) :
      ((T ⊗ₖ Z) ⊗ₖ M).submatrix f f = (T ⊗ₖ M) ⊗ₖ Z := by
    ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
    exact mul_right_comm (T i l) (Z k n) (M j m)
  have q := (Trial.keep p a b).reorder e f
  rw [l,l,r,r] at q
  exact q

omit [DecidableEq O] in
theorem Supports.flip (p : Supports X Y U V (A ⊗ₖ D) (B ⊗ₖ E) h s C) :
    Supports X Y U V (D ⊗ₖ A) (E ⊗ₖ B) h s C := by
  let e := Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm G H)
  let f := Equiv.prodCongr (Equiv.prodComm G H) (Equiv.refl O)
  have l (Z : Matrix I I ℂ) (T : Matrix H H ℂ) (M : Matrix G G ℂ) :
      (Z ⊗ₖ (T ⊗ₖ M)).submatrix e e = Z ⊗ₖ (M ⊗ₖ T) := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    exact congrArg (Z i l * ·) (mul_comm (T k n) (M j m))
  have r (Z : Matrix O O ℂ) (T : Matrix H H ℂ) (M : Matrix G G ℂ) :
      ((T ⊗ₖ M) ⊗ₖ Z).submatrix f f = (M ⊗ₖ T) ⊗ₖ Z := by
    ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
    exact congrArg (· * Z k n) (mul_comm (T j m) (M i l))
  have q := Trial.reorder p e f
  rw [l,l,r,r] at q
  exact q

def Supply (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (h : R → ℝ) (s C : ℝ) :=
  ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (A B : Matrix H H ℂ),
    Nonempty (Pair A B) ∧ Supports X Y U V A B h s C

theorem stock {K : Type} {R : K → Type} [∀ i, Fintype (R i)] {t : K → ℝ}
    {d : ∀ i, R i → ℝ} (p : ∀ i, Supply X Y U V (d i) (t i) C) (F : Finset K) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (A B : Matrix H H ℂ),
      Nonempty (Pair A B) ∧ ∀ i ∈ F, Supports X Y U V A B (d i) (t i) C := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let a := fun _ : Unit => (1 : ℝ)
    exact ⟨Unit,inferInstance,inferInstance,labelState a,labelState a,
      ⟨basisPair a a (fun _ => zero_lt_one) (fun _ => zero_lt_one) (by simp [a]) (by simp [a])⟩,
      by simp⟩
  | @insert i F _ ih =>
    obtain ⟨H,f,g,A,B,⟨l⟩,u⟩ := ih
    obtain ⟨G,k,m,D,E,⟨r⟩,v⟩ := p i
    refine ⟨H × G,inferInstance,inferInstance,A ⊗ₖ D,B ⊗ₖ E,⟨l.prod r⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with e|e
    · subst j
      exact (v.more l.density.1 l.density.2.2.1).flip
    exact (u j e).more r.density.1 r.density.2.2.1

end AngleAssembly