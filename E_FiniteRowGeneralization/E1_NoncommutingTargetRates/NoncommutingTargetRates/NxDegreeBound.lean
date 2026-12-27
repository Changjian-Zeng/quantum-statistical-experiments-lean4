import NxDegreeState

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing
open scoped Kronecker

variable {m g : ℕ} {D I O E : Type}
    [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] [DecidableEq E] {M : ℝ}

theorem degree_side_nu (hM : 1 ≤ M) (Φ : CPTPMap (Space m D I) (Space m D O))
    (hd : ∀ k, SideDegree g (Φ.kraus k)) :
    Nu M (SuperMat m D I O Φ.toLinearMap) ≤
      (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        (DimSeries m g (DimRate (Fintype.card D) M))^2 :=
  dim_channel_nu hM Φ ((degree_side _).mpr hd)

theorem degree_env_nu (hM : 1 ≤ M) (V : Matrix (Space m D O × E) (Space m D I) ℂ)
    (hv : Vᴴ * V = 1) (h : ∀ e, SideDegree g (V.submatrix (fun x => (x,e)) id)) :
    Nu M (SuperMat m D I O (CPTPMap.ofIsometry V hv).toLinearMap) ≤
      (Fintype.card I:ℝ)^2 * (Fintype.card O:ℝ)^2 *
        (DimSeries m g (DimRate (Fintype.card D) M))^2 :=
  dim_channel_nu hM _ (degree_env V hv h)

theorem degree_plain_nu {Φ : CPTPMap (Space m D I) (Fin m → D)}
    (hΦ : krausDegree g Φ.toCPMap) {Z : Sq I} (hz : IsQuantumState Z) :
    ∃ G : CPTPMap (Space m D Unit) (Space m D Unit), KrausDegree g G.toCPMap ∧
      (∀ A : Sq (Fin m → D),
        G.apply (A ⊗ₖ (1 : Sq Unit)) = Φ.apply (A ⊗ₖ Z) ⊗ₖ (1 : Sq Unit)) ∧
      ∀ M : ℝ, 1 ≤ M → Nu M (SuperMat m D Unit Unit G.toLinearMap) ≤
        (DimSeries m g (DimRate (Fintype.card D) M))^2 := by
  obtain ⟨G,hG,he⟩ := degree_plain hΦ hz
  refine ⟨G,hG,he,fun M hM => ?_⟩
  have hb := dim_channel_nu hM G hG
  simp only [Fintype.card_unit,Nat.cast_one,one_pow,one_mul] at hb
  exact hb

theorem degree_state_trace_nu {Φ : CPTPMap (Space m D I) (Space m D (O × E))}
    (hΦ : KrausDegree g Φ.toCPMap) {Z : Sq I} (hz : IsQuantumState Z) :
    ∃ G : CPTPMap (Space m D Unit) (Space m D O), KrausDegree g G.toCPMap ∧
      (∀ (A : Sq (Fin m → D)) x y, G.apply (A ⊗ₖ (1 : Sq Unit)) x y =
        ∑ e : E, Φ.apply (A ⊗ₖ Z) (x.1,x.2,e) (y.1,y.2,e)) ∧
      ∀ M : ℝ, 1 ≤ M → Nu M (SuperMat m D Unit O G.toLinearMap) ≤
        (Fintype.card O : ℝ)^2 * (DimSeries m g (DimRate (Fintype.card D) M))^2 := by
  obtain ⟨G,hG,he⟩ := degree_state_trace hΦ hz
  refine ⟨G,hG,he,fun M hM => ?_⟩
  have hb := dim_channel_nu hM G hG
  simp only [Fintype.card_unit,Nat.cast_one,one_pow,one_mul] at hb
  exact hb

end NoncommutingTargetRates
