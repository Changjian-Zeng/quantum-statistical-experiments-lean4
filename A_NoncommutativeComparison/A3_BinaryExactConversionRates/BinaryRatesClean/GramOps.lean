import GramBase

noncomputable section
namespace RayForms
open Matrix JointGrid CongruentForms QCert QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 700000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L} {A : Sq X.D} {a b : ℝ}

theorem Decomp.prod {B : Sq Y.D} (h : Ordinary c g)
    (p : Decomp c g X A a) (q : Decomp c g Y B b) :
    Decomp c g (X.prod Y) (A ⊗ₖ B) (a*b) := by
  obtain ⟨I,fi,f,hf,pf⟩ := p
  obtain ⟨J,fj,k,hk,pk⟩ := q
  refine ⟨I × J,inferInstance,fun r => (f r.1).prod (k r.2),?_,?_⟩
  · simp only [Branch.prod_gram]
    change A ⊗ₖ B = ∑ r : I × J, (f r.1).gram ⊗ₖ (k r.2).gram
    rw [hf,hk,Fintype.sum_prod_type]
    ext x y : 1
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  · simp only [Fintype.sum_prod_type,Branch.prod_val h,← Finset.mul_sum,← Finset.sum_mul,pf,pk]

theorem Decomp.add {B : Sq X.D} (p : Decomp c g X A a) (q : Decomp c g X B b) :
    Decomp c g X (A+B) (a+b) := by
  obtain ⟨I,fi,f,u,v⟩ := p
  obtain ⟨J,fj,k,l,w⟩ := q
  refine ⟨I ⊕ J,inferInstance,Sum.elim f k,?_,?_⟩
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,u,l]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,v,w]

theorem Decomp.scale (h : Ordinary c g) {t : ℝ} (ht : 0 ≤ t) (p : Decomp c g X A a) :
    Decomp c g X (t • A) (t*a) := by
  rcases ht.eq_or_lt with rfl|pos
  · simpa using Decomp.zero c g X
  obtain ⟨I,fi,f,u,v⟩ := p
  refine ⟨I,fi,fun i => (f i).stretch ht,?_,?_⟩
  · simp only [Branch.stretch_gram,← Finset.smul_sum,u]
  · simp only [Branch.stretch_val h _ pos,← Finset.mul_sum,v]

theorem Decomp.pull {B : Sq Y.D} (p : Decomp c g Y B a) (V : Matrix Y.D X.D ℂ)
    (hv : ∀ i, V * X.val i * Vᴴ ≤ Y.val i) :
    Decomp c g X (Vᴴ * B * V) a := by
  obtain ⟨I,fi,f,u,v⟩ := p
  refine ⟨I,fi,fun i => (f i).pull V hv,?_,v⟩
  change Vᴴ * B * V = ∑ i, ((f i).U * V)ᴴ * ((f i).U * V)
  rw [u]
  simp only [Branch.gram,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

end RayForms
#print axioms RayForms.Decomp.prod
#print axioms RayForms.Decomp.add
#print axioms RayForms.Decomp.scale
#print axioms RayForms.Decomp.pull
