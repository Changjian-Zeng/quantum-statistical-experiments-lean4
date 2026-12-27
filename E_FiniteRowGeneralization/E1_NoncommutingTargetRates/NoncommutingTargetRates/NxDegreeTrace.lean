import NxDegreeSide

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped Kronecker

variable {m g : ℕ} {D I O E : Type}
    [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] [DecidableEq E]

theorem degree_trace_apply (Z : Sq (I × O × E)) (x y : I × O) :
    (kronChannel (CPTPMap.id I) (CPTPMap.ofIsometry (env := E)
      (1 : Sq (O × E)) (by simp))).apply Z x y =
      ∑ e : E, Z (x.1,x.2,e) (y.1,y.2,e) := by
  let K (e : E) := Matrix.of (fun (a : I × O) (b : I × O × E) =>
    if (a.1,a.2,e) = b then (1 : ℂ) else 0)
  let f := (Fintype.equivFin E).symm
  have he (k : Fin (1 * Fintype.card E)) :
      (kronChannel (CPTPMap.id I) (CPTPMap.ofIsometry (env := E)
        (1 : Sq (O × E)) (by simp))).kraus k = K (f (finProdFinEquiv.symm k).2) := by
    ext ⟨i,a⟩ ⟨j,b,e⟩
    by_cases h : i = j <;>
      simp [kronChannel,CPTPMap.id,CPTPMap.ofIsometry,Matrix.one_apply,K,f,ite_and,h]
  trans ∑ k : Fin (1 * Fintype.card E), (K (f (finProdFinEquiv.symm k).2) * Z *
    (K (f (finProdFinEquiv.symm k).2))ᴴ) x y
  · rw [CPTPMap.apply,CPMap.apply,Matrix.sum_apply]
    apply sum_congr rfl
    intro k _
    exact congrArg (fun M : Matrix (I × O) (I × O × E) ℂ => (M * Z * Mᴴ) x y) (he k)
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,Fintype.sum_unique]
  rw [← (Fintype.equivFin E).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  simp [K,f,Matrix.mul_apply,mul_ite,ite_mul]

theorem degree_trace {Φ : CPTPMap (Space m D I) (Space m D (O × E))}
    (hΦ : KrausDegree g Φ.toCPMap) :
    ∃ G : CPTPMap (Space m D I) (Space m D O), KrausDegree g G.toCPMap ∧
    ∀ A x y, G.apply A x y = ∑ e : E, Φ.apply A (x.1,x.2,e) (y.1,y.2,e) := by
  let Ψ := CPTPMap.ofIsometry (env := E) (1 : Sq (O × E)) (by simp)
  refine ⟨_,degree_post hΦ Ψ,fun A x y => ?_⟩
  rw [CPTPMap.comp_apply]
  exact degree_trace_apply _ x y

end NoncommutingTargetRates
