import TiltStock
import AngleEstimate

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


variable {I O H G R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype R]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {A B : Matrix H H ℂ}
    {D E : Matrix G G ℂ} {s C : ℝ} {h : R → ℝ}

variable {J : Type} [Fintype J] [DecidableEq J]

def tower (A : J → Matrix O O ℂ) : Matrix (J × O) (J × O) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then A x.1 x.2 y.2 else 0

theorem tower_mono {P Q : J → Matrix O O ℂ} (g : ∀ j, P j ≤ Q j) :
    tower P ≤ tower Q := by
  let E := fun j : J => Matrix.of fun x : J × O => fun i : O =>
    if x = (j,i) then (1:ℂ) else 0
  have a (T : J → Matrix O O ℂ) :
      tower T = ∑ j, E j * T j * (E j)ᴴ := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro m _ hm
      simp [Matrix.mul_apply,E,Ne.symm hm])]
    by_cases d : i = j <;> simp [E,tower,Matrix.mul_apply,ite_mul,mul_ite,apply_ite star,d,eq_comm]
  rw [a P,a Q]
  exact Finset.sum_le_sum fun j _ => conjugate_order _ _ (g j) _

omit [Fintype O] [DecidableEq I] [DecidableEq O] in
theorem grouped (M : J → J → R → Matrix O I ℂ) (a : J → ℝ) (Z : J → Matrix I I ℂ)
    (d : J → J → R → ℝ) (t : ℝ) :
    sense (taggedKraus M) (fun z => d z.1 z.2.1 z.2.2) t (tagged a Z) =
    tower (fun k => ∑ j, a j • sense (M j k) (d j k) t (Z j)) := by
  ext ⟨k,x⟩ ⟨l,y⟩
  simp only [sense,Matrix.sum_apply,Fintype.sum_prod_type,tower,Matrix.of_apply,Matrix.smul_apply,
    Complex.real_smul]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro m _ hm
    simp [Matrix.mul_apply,taggedKraus,Ne.symm hm])]
  by_cases e : k = l
  · subst l
    simp only [tag_branch,ite_true,eq_self,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  simp [Matrix.mul_apply,taggedKraus,e,Ne.symm e]

omit [DecidableEq O] [Fintype O] [Fintype J] in
theorem tower_scale (C : ℝ) (a : J → ℝ) (Z : J → Matrix O O ℂ) :
    tower (fun k => C • (a k • Z k)) = C • named a Z := by
  ext ⟨k,x⟩ ⟨l,y⟩
  by_cases e : k = l <;> simp [tower,named,e,Complex.real_smul]

open AngleExtension
abbrev alphabet (p : Estimate X Y U V s C) := p.J × p.J × p.R

def disp (p : Estimate X Y U V s C) (z : alphabet p) := p.move z.1 z.2.1 z.2.2

theorem supply (p : Estimate X Y U V s C) : Supply X Y U V (disp p) s C := by
  let A := marked p.a p.u
  let B := marked p.a p.v
  let f : Pair A B := ⟨p.J,p.a,p.a,(fun j => slot j (p.u j)),(fun j => slot j (p.v j)),
    p.pos,p.pos,p.mass,p.mass,
    fun j k => by by_cases e : j = k <;> simp [slot_gram,e,p.unitL],
    fun j k => by by_cases e : j = k <;> simp [slot_gram,e,p.unitR],
    fun j k => by by_cases e : j = k <;> simp [slot_gram,e,p.nz],rfl,rfl⟩
  refine ⟨p.J × Bool,inferInstance,inferInstance,A,B,⟨f⟩,?_⟩
  have g : Trial (tagged p.a (input X p.u)) (tagged p.a (input Y p.v))
      (named p.a (output U p.u)) (named p.a (output V p.v)) (disp p) s C := by
    refine ⟨taggedKraus p.K,tagged_tp _ p.tp,?_,?_⟩
    · unfold disp
      rw [grouped,← tower_scale]
      exact tower_mono p.left
    unfold disp
    rw [grouped,← tower_scale]
    exact tower_mono p.right
  let e : (I × p.J × Bool) ≃ ((I × Bool) × p.J) :=
    ⟨fun z => ((z.1,z.2.2),z.2.1),fun z => (z.1.1,z.2,z.1.2),fun _ => rfl,fun _ => rfl⟩
  let u := Equiv.prodAssoc p.J Bool O
  have l (Z : Matrix I I ℂ) (x : p.J → Bool → ℂ) :
      (tagged p.a (input Z x)).submatrix e e = Z ⊗ₖ marked p.a x :=
    Matrix.ext fun i j => (tagged_input Z p.a x i j).symm
  have r (Z : Matrix O O ℂ) (x : p.J → Bool → ℂ) :
      (named p.a (output Z x)).submatrix u u = marked p.a x ⊗ₖ Z :=
    Matrix.ext fun i j => named_output Z p.a x (u i) (u j)
  have w := g.reorder e u
  rw [l,l,r,r] at w
  exact w

end AngleAssembly
