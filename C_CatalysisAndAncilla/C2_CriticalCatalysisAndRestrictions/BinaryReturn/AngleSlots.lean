import AngleSplit

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
  {x y : J → H → ℂ} {a b : J → ℝ}

def pair (x y : J → H → ℂ) (j : J) (t : Bool) := if t then y j else x j

def frame (u : J → Bool → H → ℂ) := Matrix.of fun i (z : J × Bool) => u z.1 z.2 i

def slot (j : J) (u : Bool → ℂ) (z : J × Bool) := if z.1 = j then u z.2 else 0

def factor (u : Bool → H → ℂ) (t : Bool) (k : Bool) : ℂ :=
  let W := Matrix.of fun i b => u b i
  CFC.sqrt (Wᴴ * W) k t

omit [DecidableEq H] in
theorem factor_gram (u : Bool → H → ℂ) (t s : Bool) :
    rayInner (factor u t) (factor u s) = rayInner (u t) (u s) := by
  let W := Matrix.of fun i b => u b i
  let A := CFC.sqrt (Wᴴ * W)
  have g : Aᴴ * A = Wᴴ * W := by
    rw [show A = CFC.sqrt (Wᴴ * W) from rfl,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self W).nonneg]
  exact congrArg (fun M => M t s) g

theorem slot_gram (j k : J) (u v : Bool → ℂ) :
    rayInner (slot j u) (slot k v) = if j = k then rayInner u v else 0 := by
  rw [rayInner,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (by intro l _ ne; simp [slot,ne])]
  by_cases e : j = k <;> simp [slot,e,rayInner]

omit [DecidableEq H] in
theorem off (h : PureFlags a b x y) (j k : J) (ne : j ≠ k) (t s : Bool) :
    rayInner (pair (occupied a x) (occupied b y) j t)
      (pair (occupied a x) (occupied b y) k s) = 0 := by
  have l : ∀ j k, j ≠ k → rayInner (occupied a x j) (occupied a x k) = 0 := by
    intro i l il
    by_cases p : 0 < a i <;> by_cases q : 0 < a l
    · simpa [occupied,p,q,il] using h.left i l p q
    all_goals simp [occupied,p,q,rayInner]
  have r : ∀ j k, j ≠ k → rayInner (occupied b y j) (occupied b y k) = 0 := by
    intro i l il
    by_cases p : 0 < b i <;> by_cases q : 0 < b l
    · simpa [occupied,p,q,il] using h.right i l p q
    all_goals simp [occupied,p,q,rayInner]
  have m := (occupied_cross a b x y h).2.2
  cases t <;> cases s
  · exact l j k ne
  · exact m j k ne
  · rw [inner_swap]
    exact (congrArg star (m k j ne.symm)).trans (star_zero _)
  exact r j k ne

omit [DecidableEq H] in
theorem frame_gram (h : PureFlags a b x y) :
    let u := pair (occupied a x) (occupied b y)
    let v := fun j t => slot j (factor (u j) t)
    (frame u)ᴴ * frame u = (frame v)ᴴ * frame v := by
  intro u v
  ext ⟨j,t⟩ ⟨k,s⟩
  change rayInner (u j t) (u k s) = rayInner (slot j (factor (u j) t)) (slot k (factor (u k) s))
  rw [slot_gram]
  by_cases e : j = k
  · subst k
    simp only [ite_true,factor_gram]
  rw [ite_eq_right e]
  exact off h j k e t s

def side (a : J → ℝ) (t : Bool) := labelState fun z : J × Bool =>
  if z.2 = t then a z.1 else 0

omit [DecidableEq H] [Fintype H] in
theorem frame_side (u : J → Bool → H → ℂ) (a : J → ℝ) (t : Bool) :
    frame u * side a t * (frame u)ᴴ = rayState a (fun j => u j t) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [side,labelState,mul_diagonal,frame,Matrix.of_apply,conjTranspose_apply,
    rayState,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,vecMulVec_apply,Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases t <;> simp <;> ring

end FlagAngles
