import QuantumCommon.PrefixProject

/-! Support noncontainment and distinguishing kernel vectors. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {P Q : Matrix F F ℂ}

theorem decision_support (hp : IsQuantumState P) (hq : IsQuantumState Q) :
    (¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) ↔
      ∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    apply h
    rintro _ ⟨u,rfl⟩
    obtain ⟨c,hc,ho⟩ := prefix_project (LinearMap.range Q.mulVecLin) (P *ᵥ u)
    let v := P *ᵥ u - c
    have hqv : Q *ᵥ v = 0 := by
      apply (star_dotProduct_self_eq_zero_iff _).mp
      rw [prefix_move hq.1.isHermitian]
      exact ho _ ⟨_, rfl⟩
    have hpv := hz v hqv
    have hv : v = 0 := by
      apply (star_dotProduct_self_eq_zero_iff _).mp
      change star (P *ᵥ u - c) ⬝ᵥ v = 0
      rw [star_sub, sub_dotProduct, ← prefix_move hp.1.isHermitian, hpv, dotProduct_zero,
        show star c ⬝ᵥ v = 0 from ho c hc, sub_zero]
    change P *ᵥ u ∈ LinearMap.range Q.mulVecLin
    rw [sub_eq_zero.mp hv]
    exact hc
  · rintro ⟨v,hv,hn⟩ he
    have hm : P *ᵥ (P *ᵥ v) ∈ LinearMap.range P.mulVecLin := ⟨_,rfl⟩
    obtain ⟨u,hu⟩ := he hm
    change Q *ᵥ u = P *ᵥ (P *ᵥ v) at hu
    apply hn
    apply (star_dotProduct_self_eq_zero_iff _).mp
    rw [← prefix_move hp.1.isHermitian, ← hu, prefix_move hq.1.isHermitian, hv,
      star_zero, zero_dotProduct]

theorem decision_incomparable (hp : IsQuantumState P) (hq : IsQuantumState Q) :
    ((¬ LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) ∧
      (¬ LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin)) ↔
    (∃ v, Q *ᵥ v = 0 ∧ P *ᵥ v ≠ 0) ∧ (∃ v, P *ᵥ v = 0 ∧ Q *ᵥ v ≠ 0) :=
  and_congr (decision_support hp hq) (decision_support hq hp)

end QuantumCommon
