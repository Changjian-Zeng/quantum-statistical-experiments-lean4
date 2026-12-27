import NxDegreeBase

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open scoped Kronecker

variable {m g p q : ℕ} {D I O E : Type} [DecidableEq D]

theorem side_relabel {A B : Type} (e : A → I) (f : B → O)
    {K : Matrix (Space m D O) (Space m D I) ℂ} (h : SideDegree g K) :
    SideDegree g (K.submatrix (Prod.map id f) (Prod.map id e)) :=
  fun o i => h (f o) (e i)

theorem side_scalar (K : Matrix O I ℂ) :
    SideDegree 0 ((1 : Sq (Fin m → D)) ⊗ₖ K) := by
  intro o i
  have ho : (1 : Sq (Fin m → D)) ∈ degreeSpace D m 0 := by
    rw [← slotEmbed_one ∅]
    exact slotEmbed_mem _ (by simp) _
  convert (degreeSpace D m 0).smul_mem (K o i) ho using 1
  ext x y
  simp [mul_comm]

variable [Fintype D] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] [DecidableEq E]

theorem degree_side_channel (m : ℕ) (D : Type) [Fintype D] [DecidableEq D]
    (Φ : CPTPMap I O) :
    KrausDegree 0 (kronChannel (CPTPMap.id (Fin m → D)) Φ).toCPMap := by
  rw [degree_side]
  exact fun k => side_scalar (m := m) (D := D) (Φ.kraus (finProdFinEquiv.symm k).2)

variable [Nonempty D]

omit [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [DecidableEq E] in
theorem side_mul {K : Matrix (Space m D O) (Space m D E) ℂ}
    {L : Matrix (Space m D E) (Space m D I) ℂ}
    (hk : SideDegree p K) (hl : SideDegree q L) :
    SideDegree (p+q) (K * L) := by
  intro o i
  have he : ((K * L).submatrix (fun x => (x,o)) id).submatrix id (fun x => (x,i)) =
      ∑ e, DimBody K o e * DimBody L e i := by
    ext x y
    simp only [submatrix_apply,id_eq,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.sum_apply,Matrix.of_apply]
    rw [sum_comm]
  rw [he]
  exact Submodule.sum_mem _ fun e _ => degree_mul (hk o e) (hl e i)

theorem degree_comp {Φ : CPTPMap (Space m D E) (Space m D O)}
    {Ψ : CPTPMap (Space m D I) (Space m D E)} (hΦ : KrausDegree p Φ.toCPMap)
    (hΨ : KrausDegree q Ψ.toCPMap) :
    KrausDegree (p+q) (Φ.comp Ψ).toCPMap := by
  rw [degree_side] at hΦ hΨ ⊢
  exact fun k => side_mul (hΦ (finProdFinEquiv.symm k).1) (hΨ (finProdFinEquiv.symm k).2)

theorem degree_pre {Φ : CPTPMap (Space m D E) (Space m D O)}
    (hΦ : KrausDegree g Φ.toCPMap) (Ψ : CPTPMap I E) :
    KrausDegree g (Φ.comp (kronChannel (CPTPMap.id (Fin m → D)) Ψ)).toCPMap :=
  degree_comp hΦ (degree_side_channel m D Ψ)

theorem degree_post {Φ : CPTPMap (Space m D I) (Space m D E)}
    (hΦ : KrausDegree g Φ.toCPMap) (Ψ : CPTPMap E O) :
    KrausDegree g ((kronChannel (CPTPMap.id (Fin m → D)) Ψ).comp Φ).toCPMap := by
  simpa only [zero_add] using degree_comp (degree_side_channel m D Ψ) hΦ

end NoncommutingTargetRates
