import QuantumCommon.IndexDegreeChannel
import QuantumCommon.IndexExact

/-! Uniqueness of every physical witness of a reversible noncommuting qubit pair. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
variable {A B C D : Sq (Fin 2)}

theorem indexDegree_exact_unique (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : ¬ Commute A B)
    (h : Exact (binaryRows A B) (binaryRows C D)) (g : Exact (binaryRows C D) (binaryRows A B)) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U * C * Uᴴ ∧ B = U * D * Uᴴ ∧
      (∀ T : CPTPMap (Fin 2) (Fin 2), T.apply A = C → T.apply B = D →
        ∀ M, T.apply M = Uᴴ * M * U) ∧
      (∀ T : CPTPMap (Fin 2) (Fin 2), T.apply C = A → T.apply D = B →
        ∀ M, T.apply M = U * M * Uᴴ) := by
  obtain ⟨h1,h2,hm⟩ := (indexQubit_iff ha hb hc hd).mp ⟨h,g⟩
  obtain ⟨U,hu,hv,ea,eb⟩ := indexQubit_three ha hb hc hd
    (fun e => hne (by rw [e])) h1 h2 hm
  have ne : ¬ Commute C D := by
    intro hcd
    apply hne
    show A * B = B * A
    rw [ea,eb]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one]
    rw [Matrix.mul_assoc U C D,Matrix.mul_assoc U D C,hcd.eq]
  refine ⟨U,hu,hv,ea,eb,?_,?_⟩
  · intro T ht hs M
    have ht' : T.apply A = Uᴴ * A * (Uᴴ)ᴴ := by
      rw [ht,ea,conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
    have hs' : T.apply B = Uᴴ * B * (Uᴴ)ᴴ := by
      rw [hs,eb,conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
    simpa only [conjTranspose_conjTranspose] using
      indexDegree_channel_unique (U := Uᴴ) ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
        hne (by rw [conjTranspose_conjTranspose,hv]) ht' hs' M
  · intro T ht hs M
    exact indexDegree_channel_unique hc.1.1 hd.1.1 (hc.2.trans hd.2.symm)
      ne hu (ht.trans ea) (hs.trans eb) M

end QuantumCommon
