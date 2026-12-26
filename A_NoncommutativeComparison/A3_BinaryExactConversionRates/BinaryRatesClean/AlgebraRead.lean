import AlgebraPair
import GridRead

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I W D J L : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J] [Fintype L]

theorem algebra_eval {A : L → Sq I} {m : L → ℝ} {S : Submodule ℂ (Sq I)}
    (pa : ProjectionFamily A) (h1 : (1:Sq I) ∈ S)
    (hm : ∀ {U V}, U ∈ S → V ∈ S → U*V ∈ S)
    (em : binEval A m ∈ S) (f : ℝ → ℝ) :
    binEval A (fun i => f (m i)) ∈ S := by
  classical
  have approx (T : Finset L) (g : ℝ → ℝ) :
      ∃ u : L → ℝ, binEval A u ∈ S ∧ ∀ i ∈ T, u i = g (m i) := by
    induction T using Finset.induction_on generalizing g with
    | empty => exact ⟨fun _ => 0,by simp [binEval],by simp⟩
    | @insert i T _ ih =>
      obtain ⟨u,eu,agree⟩ := ih (fun t => (g t - g (m i))/(t - m i))
      refine ⟨fun j => g (m i) + 1 * ((m j - m i)*u j),?_,?_⟩
      · have shift : binEval A (fun j => m j - m i) ∈ S := by
          have ce := S.smul_mem ((m i):ℂ) h1
          rw [Complex.coe_smul,← pa.total,Finset.smul_sum] at ce
          simpa only [binEval,sub_smul,Finset.sum_sub_distrib] using S.sub_mem em ce
        rw [binEval_affine,pa.total,one_smul,← spectral_mul pa]
        exact S.add_mem (by rw [← Complex.coe_smul]; exact S.smul_mem _ h1) (hm shift eu)
      · intro j hj
        by_cases he : m j = m i
        · simp [he]
        have ji : j ≠ i := fun e => he (congrArg m e)
        dsimp only
        rw [agree j ((Finset.mem_insert.mp hj).resolve_left ji),one_mul,
          mul_div_cancel₀ _ (sub_ne_zero.mpr he)]
        ring
  obtain ⟨u,e,t⟩ := approx Finset.univ f
  rwa [← show u = fun i => f (m i) from funext (fun i => t i (Finset.mem_univ i))]

omit [DecidableEq I] in
theorem leftRep_positive {x : W → Sq I} {Y : Sq I} (hx : BasisOrtho x)
    (hy : Y.PosSemidef) (e : ∀ j, Y * x j ∈ Submodule.span ℂ (Set.range x)) :
    (leftRep x Y).PosSemidef := by
  have eq : ∑ l, (basisK x l)ᴴ * Y * basisK x l = leftRep x Y := by
    simp only [Matrix.mul_assoc,← basis_intertwine hx e]
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul,basis_gram hx,Matrix.one_mul]
  rw [← eq]
  exact Matrix.posSemidef_sum _ (fun _ _ => hy.conjTranspose_mul_mul_same _)

theorem algebra_read {x : W → Sq (D × J)} {A : D × J → Sq (D × J)} {a m : D × J → ℝ}
    (hx : BasisOrtho x)
    (h1 : (1 : Sq (D × J)) ∈ Submodule.span ℂ (Set.range x))
    (hm : ∀ {U V}, U ∈ Submodule.span ℂ (Set.range x) → V ∈ Submodule.span ℂ (Set.range x) →
      U*V ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {U}, U ∈ Submodule.span ℂ (Set.range x) → Uᴴ ∈ Submodule.span ℂ (Set.range x))
    (pa : ProjectionFamily A) (hp : ∀ i, 0 < m i) (ha : ∀ i, 0 ≤ a i)
    (em : binEval A m = ∑ j, x j * (x j)ᴴ)
    (ea : binEval A a ∈ Submodule.span ℂ (Set.range x)) (s : ℝ) :
    RegularInput A a s (binEval A (fun i => (m i)^s*a i)).trace.re := by
  let Y := binEval A (fun i => (m i)^(s-1)*a i)
  have gen (j : W) : x j ∈ Submodule.span ℂ (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self j)
  have mass : binEval A m ∈ Submodule.span ℂ (Set.range x) := by
    rw [em]
    exact Submodule.sum_mem _ fun j _ => hm (gen j) (hs (gen j))
  have mem : Y ∈ Submodule.span ℂ (Set.range x) := by
    have b := hm (algebra_eval pa h1 hm mass (fun t => t^(s-1))) ea
    rwa [spectral_mul pa] at b
  have e (j : W) := hm mem (gen j)
  have yp : Y.PosSemidef := Matrix.posSemidef_sum _ fun i _ =>
    (atAngle_proj_pos (pa.herm i) (pa.idem i)).smul
      (mul_nonneg (rpow_nonneg (hp i).le _) (ha i))
  exact ⟨W,D × J,inferInstance,inferInstance,inferInstance,basisK x,leftRep x Y,m,
    leftRep_positive hx yp e,hp,basis_gram hx,(basis_sum x).trans em.symm,
    basis_intertwine hx e,rfl⟩

end RegularBridge
#print axioms RegularBridge.algebra_eval
#print axioms RegularBridge.leftRep_positive
#print axioms RegularBridge.algebra_read
