import FlagBasis

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

variable {I O H J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {a b : J → ℝ}

omit [DecidableEq I] in
theorem diagonal_vector (Z : Matrix I I ℂ) (p : J → ℝ) (v : I × J → ℂ) (i : I) (j : J) :
    ((Z ⊗ₖ labelState p) *ᵥ v) (i,j) = (p j : ℂ) * (Z *ᵥ (fun k => v (k,j))) i := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,labelState,
    diagonal_apply,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem label_kernel (ker : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (p : J → ℝ)
    (q : ∀ j, 0 < b j) :
    ∀ v, (Y ⊗ₖ labelState b) *ᵥ v = 0 → (X ⊗ₖ labelState p) *ᵥ v = 0 := by
  intro v h
  funext ⟨i,j⟩
  have t : Y *ᵥ (fun k => v (k,j)) = 0 := by
    funext l
    have c := congrFun h (l,j)
    rw [diagonal_vector,Pi.zero_apply] at c
    exact (mul_eq_zero.mp c).resolve_left (Complex.ofReal_ne_zero.mpr (q j).ne')
  rw [diagonal_vector,ker _ t,Pi.zero_apply,mul_zero,Pi.zero_apply]

theorem compress_pair (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (tx : X.trace = 1) (tu : U.trace = 1)
    (A : Matrix H H ℂ) (ha : A.PosSemidef)
    (W : Matrix H J ℂ) (hw : Wᴴ * W = 1)
    (p : Wᴴ * A * W = labelState a) (q : ∀ j, 0 < b j)
    (h : CommonChannel (X ⊗ₖ A) (Y ⊗ₖ (W * labelState b * Wᴴ))
      (A ⊗ₖ U) ((W * labelState b * Wᴴ) ⊗ₖ V)) (j : J) :
    CommonChannel (X ⊗ₖ labelState a) (Y ⊗ₖ labelState b)
      (labelState a ⊗ₖ U) (labelState b ⊗ₖ V) := by
  let P := (1 : Matrix I I ℂ) ⊗ₖ W
  let Q := W ⊗ₖ (1 : Matrix O O ℂ)
  have hp : Pᴴ * P = 1 := by
    simp only [P,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,hw,one_kronecker_one]
  have hq : Qᴴ * Q = 1 := by
    simp only [Q,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,hw,one_kronecker_one]
  have left : Pᴴ * (X ⊗ₖ A) * P = X ⊗ₖ labelState a := by
    simp only [P,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,mul_one,p]
  have right : Qᴴ * (A ⊗ₖ U) * Q = labelState a ⊗ₖ U := by
    simp only [Q,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,mul_one,p]
  have m : CommonChannel (X ⊗ₖ A) (P * (Y ⊗ₖ labelState b) * Pᴴ)
      (A ⊗ₖ U) (Q * (labelState b ⊗ₖ V) * Qᴴ) := by
    simpa only [P,Q,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      one_mul,mul_one] using h
  have hb : (labelState b).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast (q k).le
  have no : Nonempty O := by
    by_contra h
    let _ : IsEmpty O := ⟨fun i => h ⟨i⟩⟩
    simp [Matrix.trace] at tu
  obtain ⟨i⟩ := no
  rw [← left,← right]
  refine projection_channel (hx.kronecker ha) (hy.kronecker hb) P Q hp hq ?_ m ?_ (j,i)
  · rw [left]
    exact label_kernel ker a q
  rw [left,right,trace_kronecker,trace_kronecker,tx,tu,one_mul,mul_one]

theorem nested (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : HasPureReturn X Y U V) : HasClassicalReturn X Y U V := by
  obtain ⟨J,H,fj,dj,fh,dh,p,q,x,y,hf,r⟩ := h
  obtain ⟨ha,j,u,_⟩ := law_positive hf
  let a := projectedLaw p q x y
  let b := fun k : active q => q k
  have hb (k : active q) : 0 < b k := active_pos k
  rw [← basis_state hf] at r
  obtain ⟨R,fr,K,tp,l,t⟩ := compress_pair hx hy ker tx tu (rayState p x)
    (ray_pos hf.nonnegL x) (basis q y) (basis_iso hf) (basis_compress hf) hb r j
  exact complete (read K)
    ⟨ha,hx,tx,tu,fun k _ => read_tp K tp k,read_action K a X U l⟩
    ⟨fun k => (hb k).le,hy,ty,tv,fun k _ => read_tp K tp k,read_action K b Y V t⟩
    ⟨j,u,hb j⟩

end FlagCompletion
