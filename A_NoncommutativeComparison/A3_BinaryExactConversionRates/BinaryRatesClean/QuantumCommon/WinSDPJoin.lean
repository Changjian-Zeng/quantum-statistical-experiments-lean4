import QuantumCommon.WinSDP

/-! One Choi matrix serves any prescribed finite family of rational grids. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Finset

theorem winNetNat_dvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    winNetNat n ⊆ winNetNat m := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hm
  have hj (j : ℕ) (h : j ∈ Ico 1 n) : j*k ∈ Ico 1 (n*k) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    exact mem_Ico.mpr ⟨Nat.mul_pos hl hk, Nat.mul_lt_mul_of_pos_right hu hk⟩
  have eq (j : ℕ) : ((j*k:ℕ):ℚ) / ((n*k:ℕ):ℚ) = (j:ℚ)/n := by
    push_cast
    exact mul_div_mul_right _ _ (by positivity : (k:ℚ) ≠ 0)
  intro q hq
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨j,hj',rfl⟩ := mem_image.mp hq
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨j*k,hj j hj',eq j⟩))
  · obtain ⟨j,hj',rfl⟩ := mem_image.mp hq
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨j*k,hj j hj',congrArg Neg.neg (eq j)⟩))

theorem winSDP_join {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (u : WinFace X) (v : WinFace Y) (c : ℝ)
    (h : ∀ N : ℕ, 2 ≤ N → ∃ C, WinSDP u v c (winNetNat N) C) (S : Finset ℕ) :
    ∃ C, ∀ n ∈ S, WinSDP u v c (winNetNat (n+2)) C := by
  let M := ∏ n ∈ S, (n+2)
  have hp : 0 < M := Finset.prod_pos (fun n _ => by omega)
  have hM : 2 ≤ M*2 := by omega
  obtain ⟨C,hc,ht,ha,hq⟩ := h (M*2) hM
  refine ⟨C,fun n hn => ⟨hc,ht,ha,fun q hmem => hq q ?_⟩⟩
  have hd : n+2 ∣ M := Finset.dvd_prod_of_mem (fun i => i+2) hn
  exact winNetNat_dvd (by omega : 0 < M*2) (dvd_mul_of_dvd_left hd 2) hmem

end QuantumCommon
