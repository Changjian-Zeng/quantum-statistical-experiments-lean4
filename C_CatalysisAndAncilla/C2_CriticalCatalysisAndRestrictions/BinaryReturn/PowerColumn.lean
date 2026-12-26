import PowerFrame

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1550000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [Fintype R] {X Y : Matrix I I ℂ} {U : Matrix O O ℂ}

def column (X : Matrix I I ℂ) (u : Bool → ℂ) := rayIn I u * CFC.sqrt X

theorem column_state (hx : X.PosSemidef) (u : Bool → ℂ) :
    column X u * (column X u)ᴴ = X ⊗ₖ ray u := by
  rw [column,conjTranspose_mul,(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc (rayIn I u),CFC.sqrt_mul_sqrt_self X hx.nonneg]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [rayIn,ray,Matrix.mul_apply,ite_mul,mul_ite,apply_ite star,vecMulVec_apply]
  ring

theorem column_pair (X Y : Matrix I I ℂ) (u v : Bool → ℂ) :
    (column X u)ᴴ * column Y v = rayInner u v • ((CFC.sqrt X)ᴴ * CFC.sqrt Y) := by
  rw [column,column,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rayIn I u)ᴴ,
    rayIn_inner,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]

def stripped (X : Matrix I I ℂ) (u : Bool → ℂ) (K : J → R → Matrix (Bool × O) (I × Bool) ℂ)
    (v : J → Bool → ℂ) (k : J) (r : R) : Matrix O I ℂ :=
  (rayOut O (v k))ᴴ * (K k r * column X u)

def placed (A : J → R → Matrix O I ℂ) (v : J → Bool → ℂ) (k : J) (r : R) :=
  rayOut O (v k) * A k r

omit [Fintype J] [Fintype R] in
theorem restore (hx : X.PosSemidef) (u : Bool → ℂ)
    (K : J → R → Matrix (Bool × O) (I × Bool) ℂ) (v : J → Bool → ℂ)
    (hv : ∀ k, rayInner (v k) (v k) = 1)
    (range : ∀ k r, lands U (v k) (K k r * (X ⊗ₖ ray u) * (K k r)ᴴ))
    (k : J) (r : R) :
    placed (stripped X u K v) v k r = K k r * column X u := by
  let F := rayOut O (v k)
  let L := K k r * column X u
  have unit : Fᴴ * F = 1 := by rw [show F = rayOut O (v k) from rfl,rayOut_inner,hv,one_smul]
  obtain ⟨A,_,_,_,_,e⟩ := range k r
  have a : L * Lᴴ = F * A * Fᴴ := by
    rw [show F = rayOut O (v k) from rfl,expand,← e,
      show L = K k r * column X u from rfl,conjTranspose_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc (K k r),column_state hx]
  have z : rest F * L = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (rest F) L,a,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,rest_zero F unit,Matrix.zero_mul,Matrix.zero_mul,
      Matrix.zero_mul]
  rw [rest,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,Matrix.mul_assoc] at z
  exact z.symm

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] in
theorem placed_pair (A B : J → R → Matrix O I ℂ) (u v : J → Bool → ℂ) (k : J) (r : R) :
    (placed A u k r)ᴴ * placed B v k r = rayInner (u k) (v k) • ((A k r)ᴴ * B k r) := by
  rw [placed,placed,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rayOut O (u k))ᴴ,
    rayOut_inner,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]

theorem transport (X Y : Matrix I I ℂ) (K : J → R → Matrix (Bool × O) (I × Bool) ℂ)
    (tp : ∑ k, ∑ r, (K k r)ᴴ * K k r = 1)
    (A B : J → R → Matrix O I ℂ)
    (x y x' y' : Bool → ℂ) (u v u' v' : J → Bool → ℂ) (c : ℂ)
    (l : ∀ k r, placed A u k r = K k r * column X x)
    (g : ∀ k r, placed B v k r = K k r * column Y y)
    (q : rayInner x' y' = c * rayInner x y)
    (s : ∀ k, rayInner (u' k) (v' k) = c * rayInner (u k) (v k)) :
    (column X x')ᴴ * column Y y' = (stack (placed A u'))ᴴ * stack (placed B v') := by
  have e : (stack (placed A u))ᴴ * stack (placed B v) = (column X x)ᴴ * column Y y := by
    rw [stack_gram]
    calc
      _ = (column X x)ᴴ * (∑ k, ∑ r, (K k r)ᴴ * K k r) * column Y y := by
        simp only [l,g,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = _ := by rw [tp,Matrix.mul_one]
  rw [column_pair,q,mul_smul,← column_pair X Y,← e,stack_gram,stack_gram]
  simp only [placed_pair,s,mul_smul,Finset.smul_sum]

end FlagPowers
