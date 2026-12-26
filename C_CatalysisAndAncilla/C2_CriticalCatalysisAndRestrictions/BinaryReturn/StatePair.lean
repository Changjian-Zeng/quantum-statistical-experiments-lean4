import FlagCenter
import FlagAngles

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


structure Pair {H : Type} [Fintype H] (A B : Matrix H H ℂ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  a : J → ℝ
  b : J → ℝ
  x : J → H → ℂ
  y : J → H → ℂ
  pa : ∀ j, 0 < a j
  pb : ∀ j, 0 < b j
  ma : ∑ j, a j = 1
  mb : ∑ j, b j = 1
  lx : ∀ j k, rayInner (x j) (x k) = if j = k then 1 else 0
  ly : ∀ j k, rayInner (y j) (y k) = if j = k then 1 else 0
  cross : ∀ j k, rayInner (x j) (y k) = 0 ↔ j ≠ k
  left : rayState a x = A
  right : rayState b y = B

attribute [instance] Pair.fin Pair.dec

variable {I H G : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype G] [DecidableEq G] {A B : Matrix H H ℂ} {C D : Matrix G G ℂ}

def productVector (x : H → ℂ) (y : G → ℂ) (z : H × G) := x z.1 * y z.2

omit [DecidableEq H] [DecidableEq G] in
theorem product_inner (x y : H → ℂ) (u v : G → ℂ) :
    rayInner (productVector x u) (productVector y v) = rayInner x y * rayInner u v := by
  simp only [rayInner,productVector,Fintype.sum_prod_type,star_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq H] [DecidableEq G] [Fintype H] [Fintype G] in
theorem product_state {J K : Type} [Fintype J] [Fintype K] (a : J → ℝ) (b : K → ℝ)
    (x : J → H → ℂ) (y : K → G → ℂ) :
    rayState (fun z : J × K => a z.1 * b z.2) (fun z => productVector (x z.1) (y z.2)) =
    rayState a x ⊗ₖ rayState b y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [rayState,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,
    vecMulVec_apply,Pi.star_apply,star_mul,kronecker_apply,productVector,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [DecidableEq H] [DecidableEq G] in
def Pair.prod (p : Pair A B) (q : Pair C D) : Pair (A ⊗ₖ C) (B ⊗ₖ D) where
  J := p.J × q.J
  a z := p.a z.1 * q.a z.2
  b z := p.b z.1 * q.b z.2
  x z := productVector (p.x z.1) (q.x z.2)
  y z := productVector (p.y z.1) (q.y z.2)
  pa z := mul_pos (p.pa _) (q.pa _)
  pb z := mul_pos (p.pb _) (q.pb _)
  ma := by simp only [Fintype.sum_prod_type,← Finset.mul_sum,p.ma,q.ma,mul_one]
  mb := by simp only [Fintype.sum_prod_type,← Finset.mul_sum,p.mb,q.mb,mul_one]
  lx := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases e : i = k <;> by_cases f : j = l <;> simp [product_inner,p.lx,q.lx,e,f]
  ly := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    by_cases e : i = k <;> by_cases f : j = l <;> simp [product_inner,p.ly,q.ly,e,f]
  cross := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [product_inner,mul_eq_zero,p.cross,q.cross,ne_eq,Prod.mk.injEq]
    tauto
  left := by rw [product_state,p.left,q.left]
  right := by rw [product_state,p.right,q.right]

omit [DecidableEq H] in
theorem Pair.flags (p : Pair A B) : PureFlags p.a p.b p.x p.y := by
  have ne : (Finset.univ : Finset p.J).Nonempty := by
    by_contra h
    have t := p.ma
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at t
    exact zero_ne_one t
  obtain ⟨j,_⟩ := ne
  exact ⟨fun i => (p.pa i).le,fun i => (p.pb i).le,p.ma,p.mb,
    fun i j _ _ => p.lx i j,fun i j _ _ => p.ly i j,fun i j _ _ => (p.cross i j).mpr,
    j,p.pa j,p.pb j,fun e => (p.cross j j).mp e rfl⟩

omit [DecidableEq H] in
theorem ray_density {J : Type} [Fintype J] [DecidableEq J] (a : J → ℝ) (x : J → H → ℂ)
    (p : ∀ j, 0 < a j) (m : ∑ j, a j = 1)
    (u : ∀ j k, rayInner (x j) (x k) = if j = k then 1 else 0) :
    (rayState a x).PosSemidef ∧ (rayState a x).trace = 1 := by
  refine ⟨(Finset.sum_nonneg (s:=Finset.univ) fun j _ =>
    ((posSemidef_vecMulVec_self_star (x j)).smul (p j).le).nonneg).posSemidef,?_⟩
  have t (j : J) : (vecMulVec (x j) (star (x j))).trace = 1 := by
    rw [trace_vecMulVec,dotProduct_comm]
    exact (u j j).trans (ite_eq_left rfl)
  simp [rayState,trace_sum,trace_smul,t,Complex.real_smul,← Complex.ofReal_sum,m]

omit [DecidableEq H] in
theorem Pair.density (p : Pair A B) :
    A.PosSemidef ∧ A.trace = 1 ∧ B.PosSemidef ∧ B.trace = 1 := by
  have a := ray_density p.a p.x p.pa p.ma p.lx
  have b := ray_density p.b p.y p.pb p.mb p.ly
  rw [p.left] at a
  rw [p.right] at b
  exact ⟨a.1,a.2,b⟩

def basisPair (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ma : ∑ i, a i = 1) (mb : ∑ i, b i = 1) : Pair (labelState a) (labelState b) := by
  let u := fun i j : I => if j = i then (1:ℂ) else 0
  have l (i j : I) : rayInner (u i) (u j) = if i = j then 1 else 0 := by
    simp [u,rayInner,apply_ite star,eq_comm]
  have r (p : I → ℝ) : rayState p u = labelState p := by
    ext i j
    by_cases e : i = j <;> simp [rayState,u,labelState,Matrix.sum_apply,vecMulVec_apply,
      Matrix.smul_apply,Complex.real_smul,mul_ite,e]
  exact ⟨I,a,b,u,u,ha,hb,ma,mb,l,l,fun i j => by by_cases e : i = j <;> simp [l,e],r a,r b⟩

end AngleAssembly