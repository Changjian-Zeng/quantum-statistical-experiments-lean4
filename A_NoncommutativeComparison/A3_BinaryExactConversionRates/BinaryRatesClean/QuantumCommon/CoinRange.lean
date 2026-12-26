import QuantumCommon.CoinPath

/-! The attainable region is unchanged if one restricts every factor to
a pair of commuting two-dimensional states. -/
namespace QuantumCommon
open QCert BlockDiagMemory Finset
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coin_range_iff (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    (∃ A B : ι → Sq (Fin 2), (∀ i, IsQuantumState (A i)) ∧
      (∀ i, IsQuantumState (B i)) ∧ (∀ i, A i * B i = B i * A i) ∧
      (∀ i, commonRoot (A i) (B i) = x i) ∧
      IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc 0 1) z)
      ↔ z ∈ Set.Icc (∏ i, x i) (rootCeiling x) := by
  constructor
  · rintro ⟨A,B,ha,hb,_,he,hz⟩
    have h := joint_bounds (I:=fun _ => Fin 2) A B ha hb hz
    simpa only [he] using h
  · intro h
    obtain ⟨S,hs⟩ := root_cut_max x
    obtain ⟨u,hu,hz⟩ := coin_interval hx h.1 S (h.2.trans_eq hs)
    let A := fun i => bernState (u i).1
    let B := fun i => bernState (u i).2
    have ha (i : ι) : IsQuantumState (A i) := bern_state (hu i).1.1
    have hb (i : ι) : IsQuantumState (B i) := bern_state (hu i).1.2
    refine ⟨A,B,ha,hb,fun _ => bern_comm _ _,fun i =>
      (bern_root (hu i).1.1 (hu i).1.2).symm.trans (hu i).2,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,hle⟩ := joint_tensor (I:=fun _ => Fin 2) A B ha hb
    have he : ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc 0 1) =
        ((fun s => ∏ i, bitShape (u i) s) '' Set.Icc 0 1) := by
      exact Set.image_congr fun _ ht =>
        prod_congr rfl fun i _ => bern_profile (hu i).1.1 (hu i).1.2 ht
    rw [he] at hle ⊢
    rw [← hz,coinCost,hle.csInf_eq]
    exact hle

theorem coin_product_realization (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Icc (∏ i, x i) (rootCeiling x)) :
    ∃ A B : ι → Sq (Fin 2), (∀ i, IsQuantumState (A i)) ∧
      (∀ i, IsQuantumState (B i)) ∧ (∀ i, A i * B i = B i * A i) ∧
      (∀ i, commonRoot (A i) (B i) = x i) ∧
      ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (C D : Sq J),
        IsQuantumState C ∧ IsQuantumState D ∧ Fintype.card J = 2^Fintype.card ι ∧
        (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile C D s =
          ∏ i, commonProfile (A i) (B i) s) ∧ commonRoot C D = z := by
  obtain ⟨A,B,ha,hb,hc,hr,hm⟩ := (coin_range_iff x hx z).2 hz
  obtain ⟨J,f,d,C,D,h₁,h₂,hd,he⟩ := joint_tensor_finset (I:=fun _ => Fin 2) A B ha hb univ
  refine ⟨A,B,ha,hb,hc,hr,J,f,d,C,D,h₁,h₂,by simpa using hd,he,?_⟩
  rw [← Set.image_congr he] at hm
  exact (profile_min h₁.1 h₂.1).unique hm

end QuantumCommon
