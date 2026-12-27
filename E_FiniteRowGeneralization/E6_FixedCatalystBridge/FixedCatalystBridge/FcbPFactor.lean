import FcbPTarget

namespace FixedCatalystBridge
open Matrix QuantumCommon QCert BlockDiagMemory CatalyticStructure
open scoped Kronecker ComplexOrder MatrixOrder

variable {I D T E : Type}

theorem ray_split [Fintype E] [Fintype D] [DecidableEq D] {y : D → ℂ}
    (hy : star y ⬝ᵥ y = 1) (z : E → D → ℂ) (hz : ∑ e, vecProj (z e) = vecProj y) (e : E) :
    z e = (star y ⬝ᵥ z e) • y := by
  let P := 1 - vecProj y
  have hp : P.PosSemidef := (state_effect (ray_state hy)).2
  have h : ∑ e, (P * vecProj (z e)).trace = 0 := by
    rw [← trace_sum,← Matrix.mul_sum,hz]
    unfold P vecProj
    rw [Matrix.sub_mul,Matrix.one_mul,vecMulVec_mul_vecMulVec,hy,one_smul,sub_self,trace_zero]
  have hw := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    (positive_trace_product hp (vecProj_posSemidef (z k))).1)).mp h e (Finset.mem_univ _)
  have he := (positive_trace_product hp (vecProj_posSemidef (z e))).2.mp hw
  unfold P vecProj at he
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,vecMulVec_mul_vecMulVec] at he
  by_cases h₀ : z e = 0
  · simp [h₀]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h₀
  have hk' : star (z e k) ≠ 0 := star_ne_zero.mpr hk
  funext a
  apply mul_right_cancel₀ hk'
  have g := congrArg (fun A : Sq D => A a k) he
  simpa only [vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,Pi.star_apply,Pi.smul_apply,mul_assoc,mul_left_comm,mul_comm]
    using g

theorem ray_env_dot [Fintype E] [Fintype D] (a b : E → ℂ) (x y : D → ℂ) :
    ∑ e, star (a e • x) ⬝ᵥ (b e • y) = (star x ⬝ᵥ y) * (star a ⬝ᵥ b) := by
  rw [show star a ⬝ᵥ b = ∑ i, star (a i) * b i from rfl,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem ray_env_vec [Fintype E] {a : E → ℂ} (ha : star a ⬝ᵥ a = 1) (y : D → ℂ) :
    ∑ e, vecProj (a e • y) = vecProj y := by
  ext i j : 1
  rw [Matrix.sum_apply]
  calc
    _ = (star a ⬝ᵥ a) * vecProj y i j := by
      rw [dotProduct,Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [vecProj_apply,Pi.smul_apply,smul_eq_mul,star_mul,Pi.star_apply]
      ring
    _ = _ := by rw [ha,one_mul]

variable [Fintype T] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Nonempty D] {x : T → I → ℂ} {y : T → D → ℂ}

theorem ray_factor_iff (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1) :
    Exact (fun i => vecProj (x i)) (fun i => vecProj (y i)) ↔
      ∃ (E : Type) (_f : Fintype E) (a : T → E → ℂ),
        (∀ i, star (a i) ⬝ᵥ a i = 1) ∧
        ∀ i j, (star (y i) ⬝ᵥ y j) * (star (a i) ⬝ᵥ a j) = star (x i) ⬝ᵥ x j := by
  constructor
  · intro h
    obtain ⟨r,z,hg,hz⟩ := ray_column_iff.mp h
    let a := fun i e => star (y i) ⬝ᵥ z i e
    have g (i j : T) : (star (y i) ⬝ᵥ y j) * (star (a i) ⬝ᵥ a j) = star (x i) ⬝ᵥ x j := by
      rw [← ray_env_dot,← hg]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg₂ (fun u v => star u ⬝ᵥ v)
        (ray_split (hy i) (z i) (hz i) e).symm (ray_split (hy j) (z j) (hz j) e).symm
    exact ⟨_,_,a,fun i => by simpa only [hy,hx,one_mul] using g i i,g⟩
  rintro ⟨E,_,a,ha,hg⟩
  exact ray_columns (fun i e => a i e • y i)
    (fun i j => (ray_env_dot _ _ _ _).trans (hg i j))
    (fun i => ray_env_vec (ha i) (y i))

theorem ray_blocks_iff (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) (hy : ∀ i, star (y i) ⬝ᵥ y i = 1)
    (n m : ℕ) :
    plainBlocks (fun i => vecProj (x i)) (fun i => vecProj (y i)) n m ↔
      ∃ (E : Type) (_f : Fintype E) (a : T → E → ℂ),
        (∀ i, star (a i) ⬝ᵥ a i = 1) ∧
        ∀ i j, (star (y i) ⬝ᵥ y j)^m * (star (a i) ⬝ᵥ a j) = (star (x i) ⬝ᵥ x j)^n := by
  obtain ⟨u,hu,hu'⟩ := ray_tensor x n
  obtain ⟨v,hv,hv'⟩ := ray_tensor y m
  have hn (i : T) : star (u i) ⬝ᵥ u i = 1 := by rw [hu',hx,one_pow]
  have hm (i : T) : star (v i) ⬝ᵥ v i = 1 := by rw [hv',hy,one_pow]
  unfold plainBlocks
  simp_rw [hu,hv,ray_factor_iff hn hm,hu',hv']

theorem ray_align [Fintype E] {u v : E → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (h : star u ⬝ᵥ v = 1) : u = v := by
  have h' : star v ⬝ᵥ u = 1 := by rw [star_dotProduct,h,star_one]
  apply sub_eq_zero.mp
  rw [← star_dotProduct_self_eq_zero_iff,star_sub,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,hu,h,h',hv,sub_self]

end FixedCatalystBridge

