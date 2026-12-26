import QuantumCommon.MaskSparseModel

/-! Dimension-aware realization of the entire partition interval.
Each factor is a commuting binary experiment. At most one needs a
three-dimensional space; all other factors are represented on Fin 2. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

private def coinLaw (u : ℝ) : Fin 2 → ℝ := ![u,1-u]
private def coinState (u : ℝ) : Sq (Fin 2) :=
  diagonal (fun j => (coinLaw u j : ℂ))

private theorem coin_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : ∀ j, 0 ≤ coinLaw u j := by
  intro j
  fin_cases j
  · exact hu.1
  · exact sub_nonneg.mpr hu.2

private theorem coin_state {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    IsQuantumState (coinState u) := by
  constructor
  · rw [coinState,posSemidef_diagonal_iff]
    exact fun j => Complex.nonneg_iff.mpr ⟨coin_nonneg hu j, rfl⟩
  · simp [coinState,coinLaw, trace_diagonal, Fin.sum_univ_two]

private theorem coin_profile {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (h : u = 1 ∨ v = 1) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (coinState u) (coinState v) s = edgeSeg u v s := by
  have e (w : ℝ) : coinState w = (1 : Sq (Fin 2)) *
      diagonal (fun j => (coinLaw w j : ℂ)) * (1 : Sq (Fin 2))ᴴ := by simp [coinState]
  rw [profile_eq isUnit_one (coin_nonneg hu) (coin_nonneg hv) (e u) (e v) hs]
  rcases h with rfl | rfl
  · by_cases hh : 0 < v <;>
      simp [edgeSeg,pressure,Fin.sum_univ_two,sharedWeight,sharedRatio,colMass,coinLaw,hh]
  · by_cases hh : 0 < u <;>
      simp [edgeSeg,pressure,Fin.sum_univ_two,sharedWeight,sharedRatio,colMass,coinLaw,hh]

private theorem diagonal_commutes {n : ℕ} (f g : Fin n → ℂ) :
    diagonal f * diagonal g = diagonal g * diagonal f := by
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  exact funext fun i => mul_comm _ _

private theorem small_pair {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ∃ (n : ℕ) (A B : Sq (Fin n)), (n = 2 ∨ n = 3) ∧ ((u = 1 ∨ v = 1) → n = 2) ∧
      IsQuantumState A ∧ IsQuantumState B ∧ A*B = B*A ∧
      commonRoot A B = min u v ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s = edgeSeg u v s := by
  by_cases h : u = 1 ∨ v = 1
  · refine ⟨2,coinState u,coinState v,Or.inl rfl,fun _ => rfl,
      coin_state hu,coin_state hv,diagonal_commutes _ _,?_,fun _ hs => coin_profile hu hv h hs⟩
    have e : commonProfile (coinState u) (coinState v) '' Set.Icc 0 1 =
        edgeSeg u v '' Set.Icc 0 1 := Set.image_congr fun _ hs => coin_profile hu hv h hs
    have m := profile_min (coin_state hu).1 (coin_state hv).1
    rw [e] at m
    exact m.unique (edge_seg_min hu.1 hv.1)
  · exact ⟨3,crossLeft u,crossRight v,Or.inr rfl,fun hh => (h hh).elim,
      crossLeft_state hu,crossRight_state hv,diagonal_commutes _ _,cross_root hu hv,
      fun _ hs => cross_profile hu hv hs⟩

theorem sparse_dimension {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι)
    {z : ℝ} (hl : (∏ i, x i) ≤ z)
    (hu : z ≤ min (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i)) :
    ∃ (E : Finset ι) (d : ι → ℕ) (A B : ∀ i, Sq (Fin (d i))),
      E.card ≤ 1 ∧ (∀ i, d i = 2 ∨ d i = 3) ∧ (∀ i, i ∉ E → d i = 2) ∧
      (∀ i, IsQuantumState (A i)) ∧ (∀ i, IsQuantumState (B i)) ∧
      (∀ i, A i * B i = B i * A i) ∧
      (∀ i, commonRoot (A i) (B i) = x i) ∧
      IsLeast ((fun s => ∏ i, commonProfile (A i) (B i) s) '' Set.Icc 0 1) z := by
  obtain ⟨a,b,E,hE,ha,hb,hm,ho,hp⟩ := sparse_partition x h S hl hu
  choose d A B hd hd' hA hB hc hr he using fun i => small_pair (ha i) (hb i)
  exact ⟨E,d,A,B,hE,hd,fun i hi => hd' i (ho i hi),hA,hB,hc,fun i => (hr i).trans (hm i),
    edge_family_min ha hb hp (fun i => commonProfile (A i) (B i)) he⟩

end QuantumCommon