import QuantumCommon.AltSepContinuous

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

set_option maxHeartbeats 1200000

/-- Rational choices for one matrix on a fixed grid. -/
structure AltGridEntry (u : WinFace X) (v : WinFace Y) (N : ℕ) where
  m : ℕ
  bound : m ≤ altDim u.W v.W
  q : Fin m → winNetNat N
  z : Fin m → u.W → ℚ × ℚ
  w : AltRow u.W v.W → ℚ

/-- The grid, choices of tests and every Gram factor are fixed across
    the compact parameter set. The passing entry may vary with the point. -/
theorem altFails_uniform_table (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) {K : Set ℝ} (hk : IsCompact K) (hk' : K ⊆ Ici 1)
    (hn : ∀ c ∈ K, ¬ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∃ S : Finset (AltGridEntry u v N × (u.W × v.W → u.W × v.W → ℚ × ℚ) × ℚ),
      ∀ c ∈ K, ∃ t ∈ S, altBoxCheck (altCheck u v c t.1.q t.1.z t.1.w) t.2.1 t.2.2 := by
  classical
  let J := Σ n : {n : ℕ // 2 ≤ n}, AltGridEntry u v n.val
  let A (j : J) (c : K) := altCheck u v c.val j.2.q j.2.z j.2.w
  have hc (j : J) : Continuous (A j) :=
    altCheck_continuous_param u v j.2.q j.2.z j.2.w continuous_subtype_val
      (fun c => zero_lt_one.trans_le (hk' c.property))
  have hp (c : K) (_ : c ∈ (univ : Set K)) : ∃ j, (A j c).PosDef := by
    obtain ⟨n, h₁, m, h₂, q, z, w, h⟩ :=
      (altFails_global hx hy u v (hk' c.property)).mp (hn _ c.property)
    exact ⟨⟨⟨n, h₁⟩, ⟨m, h₂, q, z, w⟩⟩, h⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨S, hS⟩ := altBox_finite_cover isCompact_univ hc hp
  let M := ∏ t ∈ S, t.1.1.val
  have hm : 0 < M := Finset.prod_pos (fun t _ => lt_of_lt_of_le (by decide : 0 < 2) t.1.1.property)
  let N := M * 2
  have hN : 2 ≤ N := by unfold N; omega
  have he (t : S) : winNetNat t.val.1.1.val ⊆ winNetNat N := by
    have hd : t.val.1.1.val ∣ M := Finset.dvd_prod_of_mem _ t.property
    exact winNetNat_dvd (by omega : 0 < N) (dvd_mul_of_dvd_left hd 2)
  let entry (t : S) : AltGridEntry u v N :=
    let j := t.val.1.2
    ⟨j.m, j.bound, fun i => ⟨(j.q i).val, he t (j.q i).property⟩, j.z, j.w⟩
  let lift (t : S) := (entry t, t.val.2)
  refine ⟨N, hN, S.attach.image lift, fun c h => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hS ⟨c,h⟩ (mem_univ _)
  exact ⟨lift ⟨t,ht⟩, Finset.mem_image.mpr ⟨⟨t,ht⟩, Finset.mem_attach _ _, rfl⟩, ht'⟩

/-- A common denominator suffices throughout the compact parameter set. -/
theorem altFails_uniform_grid (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (u : WinFace X) (v : WinFace Y) {K : Set ℝ} (hk : IsCompact K) (hk' : K ⊆ Ici 1)
    (hn : ∀ c ∈ K, ¬ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ c ∈ K, AltFails u v c (winNetNat N) := by
  obtain ⟨N, hN, S, hS⟩ := altFails_uniform_table hx hy u v hk hk' hn
  refine ⟨N, hN, fun c hc => ?_⟩
  obtain ⟨⟨j, L, r⟩, _, h⟩ := hS c hc
  refine ⟨j.m, j.bound, j.q, j.z, j.w, ?_⟩
  exact (altPosDef_iff_rat_box (altSlack_hermitian _ _ _)).mpr ⟨L, r, h⟩

end QuantumCommon

