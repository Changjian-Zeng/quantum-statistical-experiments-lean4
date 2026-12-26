import FlagProjection

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {J H : Type} [Fintype J] [DecidableEq J] [Fintype H]
  {a b : J → ℝ} {x y : J → H → ℂ}

def active (b : J → ℝ) := Finset.univ.filter fun j => 0 < b j

def basis (b : J → ℝ) (y : J → H → ℂ) : Matrix H (active b) ℂ :=
  Matrix.of fun i j => y j i

def projectedLaw (a b : J → ℝ) (x y : J → H → ℂ) (j : active b) :=
  a j * ‖rayInner (x j) (y j)‖ ^ 2

omit [DecidableEq J] in
theorem active_pos (j : active b) : 0 < b j := (Finset.mem_filter.mp j.property).2

theorem law_positive (h : PureFlags a b x y) :
    (∀ j, 0 ≤ projectedLaw a b x y j) ∧ (∃ j, 0 < projectedLaw a b x y j ∧ 0 < b j) := by
  refine ⟨fun j => mul_nonneg (h.nonnegL j) (sq_nonneg _),?_⟩
  obtain ⟨j,p,q,c⟩ := h.common
  exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩,
    mul_pos p (sq_pos_of_pos (norm_pos_iff.mpr c)),q⟩

theorem basis_iso (h : PureFlags a b x y) : (basis b y)ᴴ * basis b y = 1 := by
  ext i j
  change rayInner (y i) (y j) = _
  rw [h.right i j (active_pos i) (active_pos j),Matrix.one_apply]
  simp only [Subtype.val_inj]

theorem basis_state (h : PureFlags a b x y) :
    basis b y * labelState (fun j : active b => b j) * (basis b y)ᴴ = rayState b y := by
  unfold rayState
  have r : ∑ k ∈ active b, b k • vecMulVec (y k) (star (y k)) =
      ∑ k, b k • vecMulVec (y k) (star (y k)) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have t : b k = 0 := (le_of_not_gt fun z =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)).antisymm (h.nonnegR k)
    simp [t]
  rw [← r,← Finset.sum_coe_sort (active b) (fun k => b k • vecMulVec (y k) (star (y k)))]
  ext i j
  simp only [basis,labelState,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Matrix.diagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.real_smul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq J] in
theorem basis_column (v : H → ℂ) (i j : active b) :
    ((basis b y)ᴴ * vecMulVec v (star v) * basis b y) i j =
      star (rayInner v (y i)) * rayInner v (y j) := by
  simp only [basis,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,rayInner,star_sum,star_mul,star_star]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul,mul_assoc]

theorem basis_compress (h : PureFlags a b x y) :
    (basis b y)ᴴ * rayState a x * basis b y = labelState (projectedLaw a b x y) := by
  ext i j
  simp only [rayState,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,basis_column,Complex.real_smul,labelState,diagonal_apply]
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_univ _) (by
    intro k _ hk
    rcases (h.nonnegL k).eq_or_lt with e|e
    · simp [← e]
    simp [h.mixed k i e (active_pos i) hk])]
  rcases (h.nonnegL i).eq_or_lt with e|e
  · simp [projectedLaw,← e]
  by_cases ij : i = j
  · subst j
    simp only [ite_true,projectedLaw,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj,RCLike.star_def]
    ring
  simp [ij,h.mixed i j e (active_pos j) (fun z => ij (Subtype.ext z))]

omit [DecidableEq J] [Fintype H] in
theorem ray_pos (p : ∀ j, 0 ≤ a j) (x : J → H → ℂ) : (rayState a x).PosSemidef :=
  (Finset.sum_nonneg fun j _ =>
    ((posSemidef_vecMulVec_self_star (x j)).smul (p j)).nonneg).posSemidef

theorem reverse_flags (h : PureFlags a b x y) : PureFlags b a y x := by
  have d (u v : H → ℂ) : rayInner v u = star (rayInner u v) := by
    simp [rayInner,star_sum,star_mul]
  refine ⟨h.nonnegR,h.nonnegL,h.massR,h.massL,h.right,h.left,?_,?_⟩
  · intro j k p q ne
    rw [d,h.mixed k j q p ne.symm,star_zero]
  obtain ⟨j,p,q,c⟩ := h.common
  exact ⟨j,q,p,by rw [d]; exact star_ne_zero.mpr c⟩

end FlagCompletion
