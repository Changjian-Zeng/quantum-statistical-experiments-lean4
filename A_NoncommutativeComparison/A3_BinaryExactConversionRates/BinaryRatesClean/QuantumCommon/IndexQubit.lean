import QuantumCommon.IndexAxis
import QuantumCommon.IndexExchange
import QuantumCommon.SpanConst

/-! Three real readings identify a normalized faithful binary qubit experiment. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 2200000

variable {A B C D S T U V : Sq (Fin 2)}

theorem indexQubit_unitary (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : A ≠ B)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t = commonProfile C D t)
    (hm : meanPair A B B = meanPair C D D) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U*C*Uᴴ ∧ B = U*D*Uᴴ := by
  obtain ⟨d,hp,hne',hf⟩ := indexAxis_exists ha hb
  obtain ⟨b,hq,_,hg⟩ := indexAxis_exists hc hd
  obtain ⟨S,U,hs⟩ := hf (Equiv.refl _)
  obtain ⟨T,V,ht⟩ := hg (Equiv.refl _)
  change IndexAxis A B S U d at hs
  change IndexAxis C D T V b at ht
  have hi := indexFrequency_log hp (hne' hne)
  have hr : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, colMass S i * Real.exp (Real.log (d i) * t)) =
      ∑ j, colMass T j * Real.exp (Real.log (b j) * t) := by
    intro t hst
    rw [← hs.2.2.2.2.2.1 t hst, ← ht.2.2.2.2.2.1 t hst,h t hst]
  obtain ⟨e,he⟩ := indexFrequency_perm (b := fun i => Real.log (b i))
    (colMass_pos hs.1.isUnit) hi hr
  have hh : b ∘ e = d := by
    funext i
    exact (indexLog_eq_iff (hq (e i)) (hp i)).mp (congrFun he i)
  obtain ⟨R,W,hR⟩ := hg e
  rw [hh] at hR
  exact indexAxis_unitary hp (hne' hne) hs hR h hm

theorem indexQubit_three (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : A ≠ B) (h1 : commonProfile A B (1/3) = commonProfile C D (1/3))
    (h2 : commonProfile A B (2/3) = commonProfile C D (2/3))
    (hm : meanPair A B B = meanPair C D D) :
    ∃ U : Sq (Fin 2), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ A = U*C*Uᴴ ∧ B = U*D*Uᴴ := by
  apply indexQubit_unitary ha hb hc hd hne _ hm
  apply indexProfile_samples ha hb hc hd 3 (by decide) (by simp)
  intro n hn hl
  interval_cases n
  · simpa using h1
  · simpa using h2

theorem indexQubit_exact (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (h1 : commonProfile A B (1/3) = commonProfile C D (1/3))
    (h2 : commonProfile A B (2/3) = commonProfile C D (2/3))
    (hm : meanPair A B B = meanPair C D D) :
    Exact (binaryRows A B) (binaryRows C D) ∧ Exact (binaryRows C D) (binaryRows A B) := by
  by_cases ne : A = B
  · have he : ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t = commonProfile C D t := by
      apply indexProfile_samples ha hb hc hd 3 (by decide) (by simp)
      intro n hn hl
      interval_cases n
      · simpa using h1
      · simpa using h2
    have ne' := (profile_half_log_eq_zero_iff hc hd).mp (by
      rw [← he (1/2) (by constructor <;> norm_num)]
      exact (profile_half_log_eq_zero_iff ha hb).mpr ne)
    subst B D
    obtain ⟨P,hp⟩ := constant_state_channel (Fin 2) C ⟨hc.1.posSemidef,hc.2⟩
    obtain ⟨Q,hq⟩ := constant_state_channel (Fin 2) A ⟨ha.1.posSemidef,ha.2⟩
    refine ⟨⟨P,fun i => ?_⟩,⟨Q,fun i => ?_⟩⟩
    · fin_cases i <;> simp [binaryRows,hp,ha.2]
    · fin_cases i <;> simp [binaryRows,hq,hc.2]
  obtain ⟨U,hu,hv,ea,eb⟩ := indexQubit_three ha hb hc hd ne h1 h2 hm
  apply index_unitary_channels hu hv
  intro i
  fin_cases i
  · exact ea
  · exact eb

end QuantumCommon
