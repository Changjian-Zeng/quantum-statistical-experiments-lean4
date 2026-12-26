import QuantumCommon.AltQuadMono
import QuantumCommon.AltSepGrid

/-! A single choice of grid points, directions and equality multipliers. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder
set_option maxHeartbeats 600000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {K : Set ℝ} {p : ℝ}
  (u : WinFace X) (v : WinFace Y)

/-- One strict certificate is valid on the full interval below an infeasible scale.
    The same rational lower bound works throughout the interval. -/
theorem altFails_below (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef) (hp : 1 ≤ p)
    (hn : ¬ ∃ Ψ, WinMeets u v Ψ p) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ (j : AltGridEntry u v N) (r : ℚ), 0 < r ∧
      ∀ c : ℝ, 0 < c → c ≤ p →
      (altCheck u v c j.q j.z j.w).PosDef ∧
      (altCheck u v c j.q j.z j.w - (r : ℝ) • (1 : Sq (u.W × v.W))).PosSemidef := by
  obtain ⟨N,hN,m,hm,q,z,w,h⟩ := (altFails_global hx hy u v hp).mp hn
  obtain ⟨r,hr,hr'⟩ := altPosDef_rat_lower h
  refine ⟨N,hN,⟨m,hm,q,z,w⟩,r,hr,fun c hc hcp =>
    ⟨altCheck_mono u v hy hc hcp q z w h,?_⟩⟩
  simpa only [sub_add_sub_cancel] using (altCheck_antitone u v hy hc hcp q z w).add hr'

theorem altFails_uniform_lower (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hk : IsCompact K) (hne : K.Nonempty) (hk' : K ⊆ Ici 1)
    (hn : ∀ c ∈ K, ¬ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ (j : AltGridEntry u v N) (r : ℚ), 0 < r ∧
      ∀ c ∈ K, (altCheck u v c j.q j.z j.w).PosDef ∧
        (altCheck u v c j.q j.z j.w - (r : ℝ) • (1 : Sq (u.W × v.W))).PosSemidef := by
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn hne continuous_id.continuousOn
  obtain ⟨N,hN,j,r,hr,h⟩ := altFails_below u v hx hy (hk' hp) (hn p hp)
  exact ⟨N,hN,j,r,hr,fun c hc => h c (zero_lt_one.trans_le (hk' hc)) (hm hc)⟩

theorem altFails_uniform_one (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hk : IsCompact K) (hne : K.Nonempty) (hk' : K ⊆ Ici 1)
    (hn : ∀ c ∈ K, ¬ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ m : ℕ, m ≤ altDim u.W v.W ∧
      ∃ (q : Fin m → winNetNat N) (z : Fin m → u.W → ℚ × ℚ) (w : AltRow u.W v.W → ℚ),
        ∀ c ∈ K, (altCheck u v c q z w).PosDef := by
  obtain ⟨N,hN,j,_,_,h⟩ := altFails_uniform_lower u v hx hy hk hne hk' hn
  exact ⟨N,hN,j.m,j.bound,j.q,j.z,j.w,fun c hc => (h c hc).1⟩

/-- Checking one box at the maximum is sufficient and necessary. -/
theorem altFails_max_box_iff (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hk' : K ⊆ Ici 1) (hm : IsGreatest K p) :
    (∀ c ∈ K, ¬ ∃ Ψ, WinMeets u v Ψ c) ↔
    ∃ N : ℕ, 2 ≤ N ∧ ∃ (j : AltGridEntry u v N)
      (L : u.W × v.W → u.W × v.W → ℚ × ℚ) (r : ℚ),
      altBoxCheck (altCheck u v p j.q j.z j.w) L r := by
  constructor
  · intro h
    obtain ⟨N,hN,m,hm',q,z,w,hp⟩ := (altFails_global hx hy u v (hk' hm.1)).mp (h p hm.1)
    obtain ⟨L,r,hL⟩ := (altPosDef_iff_rat_box hp.1).mp hp
    exact ⟨N,hN,⟨m,hm',q,z,w⟩,L,r,hL⟩
  · rintro ⟨N,hN,j,L,r,hL⟩ c hc
    have hp : (altCheck u v p j.q j.z j.w).PosDef :=
      (altPosDef_iff_rat_box (altSlack_hermitian _ _ _)).mpr ⟨L,r,hL⟩
    exact (altFails_global hx hy u v (hk' hc)).mpr ⟨N,hN,j.m,j.bound,j.q,j.z,j.w,
      altCheck_mono u v hy (zero_lt_one.trans_le (hk' hc)) (hm.2 hc) j.q j.z j.w hp⟩

/-- The finite table only needs to vary the rational Gram data. -/
theorem altFails_uniform_one_table (hx : (X 0).PosSemidef) (hy : (Y 0).PosSemidef)
    (hk : IsCompact K) (hne : K.Nonempty) (hk' : K ⊆ Ici 1)
    (hn : ∀ c ∈ K, ¬ ∃ Ψ, WinMeets u v Ψ c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ (j : AltGridEntry u v N)
      (S : Finset ((u.W × v.W → u.W × v.W → ℚ × ℚ) × ℚ)),
      ∀ c ∈ K, ∃ t ∈ S, altBoxCheck (altCheck u v c j.q j.z j.w) t.1 t.2 := by
  classical
  obtain ⟨N,hN,j,_,_,h⟩ := altFails_uniform_lower u v hx hy hk hne hk' hn
  let A (_ : Unit) (c : K) := altCheck u v c.val j.q j.z j.w
  have hc (k : Unit) : Continuous (A k) :=
    altCheck_continuous_param u v j.q j.z j.w continuous_subtype_val
      (fun c => zero_lt_one.trans_le (hk' c.property))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨S,hS⟩ := altBox_finite_cover isCompact_univ hc
    (fun c _ => ⟨(),(h _ c.property).1⟩)
  refine ⟨N,hN,j,S.image Prod.snd,fun c h' => ?_⟩
  obtain ⟨t,ht,he⟩ := hS ⟨c,h'⟩ (mem_univ _)
  exact ⟨t.2,Finset.mem_image.mpr ⟨t,ht,rfl⟩,he⟩

end QuantumCommon
