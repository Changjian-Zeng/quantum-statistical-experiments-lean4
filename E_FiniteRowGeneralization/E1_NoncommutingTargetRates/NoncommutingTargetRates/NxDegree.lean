import NxDegreeCarry

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped Kronecker

variable {m g : ℕ} {D I O E : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {M : ℝ}

scoped notation "CarryChannel" => (fun (E : Type) [Fintype E] [DecidableEq E]
    {m : ℕ} {D I O : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (Φ : CPTPMap (Space m D I) (Space m D O)) =>
  relabel (Equiv.symm (Equiv.prodAssoc (Fin m → D) I E))
    (Equiv.symm (Equiv.prodAssoc (Fin m → D) O E))
    (kronChannel Φ (CPTPMap.id E)))

theorem degree_carry (E : Type) [Fintype E] [DecidableEq E]
    {Φ : CPTPMap (Space m D I) (Space m D O)} (hΦ : KrausDegree g Φ.toCPMap) :
    KrausDegree g (CarryChannel E Φ).toCPMap := by
  intro k o i
  by_cases h : o.2 = i.2
  · convert hΦ (finProdFinEquiv.symm k).1 o.1 i.1 using 1
    ext x y
    simp [relabel,kronChannel,CPTPMap.id,h]
    rfl
  · convert (DimLow m D g).zero_mem using 1
    ext x y
    simp [relabel,kronChannel,CPTPMap.id,h]

theorem carry_super (E : Type) [Fintype E] [DecidableEq E]
    (Φ : CPTPMap (Space m D I) (Space m D O)) :
    SuperMat m D (I × E) (O × E) (CarryChannel E Φ).toLinearMap =
      Carry E (SuperMat m D I O Φ.toLinearMap) := by
  ext x y
  change (CarryChannel E Φ).toCPMap.apply (single _ _ 1) _ _ =
    if carrySide x = carrySide y then Φ.toCPMap.apply (single _ _ 1) _ _ else 0
  rw [dim_cp_entry,dim_cp_entry]
  simp only [relabel,kronChannel,CPTPMap.id,submatrix_apply,Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply,Matrix.one_apply,carrySide,carryStep,opPair,Equiv.coe_fn_mk,
    Prod.mk.injEq]
  let L := fun r : Fin Φ.krausLen => Φ.kraus r
    ((fun i => (x.1 i).1),x.2.1.1) ((fun i => (y.1 i).1),y.2.1.1)
  let R := fun r : Fin Φ.krausLen => Φ.kraus r
    ((fun i => (x.1 i).2),x.2.2.1) ((fun i => (y.1 i).2),y.2.2.1)
  change (∑ r : Fin (Φ.krausLen * 1),
    (L (finProdFinEquiv.symm r).1 * if x.2.1.2 = y.2.1.2 then 1 else 0) *
      star (R (finProdFinEquiv.symm r).1 * if x.2.2.2 = y.2.2.2 then 1 else 0)) =
    if x.2.1.2 = y.2.1.2 ∧ x.2.2.2 = y.2.2.2 then ∑ r, L r * star (R r) else 0
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Equiv.symm_apply_apply]
  by_cases ha : x.2.1.2 = y.2.1.2 <;> by_cases hb : x.2.2.2 = y.2.2.2 <;> simp [ha,hb]

theorem degree_carry_nu [Nonempty D] (E : Type) [Fintype E] [DecidableEq E] (hM : 1 ≤ M)
    {Φ : CPTPMap (Space m D I) (Space m D O)} (hΦ : KrausDegree g Φ.toCPMap) :
    Nu M (SuperMat m D (I × E) (O × E) (CarryChannel E Φ).toLinearMap) ≤
      (Fintype.card E:ℝ)^2 * ((Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        (DimSeries m g (DimRate (Fintype.card D) M))^2) := by
  rw [carry_super]
  exact (carry_nu E hM _).trans (mul_le_mul_of_nonneg_left
    (dim_channel_nu hM Φ hΦ) (sq_nonneg _))

end NoncommutingTargetRates
