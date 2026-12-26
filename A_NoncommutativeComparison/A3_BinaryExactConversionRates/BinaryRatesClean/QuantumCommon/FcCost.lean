import QuantumCommon.FcDomain

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

def fcMass (J : Finset (Fin 2)) (t : ℝ) (i : Fin 2) : ℝ :=
  if i ∈ J then 1 else exp (-t)

def FcAt (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (J : Finset (Fin 2)) (t : ℝ) : Prop :=
  0 ≤ t ∧ FcFits X Y (fcMass J t)

def fcCost (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (J : Finset (Fin 2)) :=
  sInf {t | FcAt X Y J t}

theorem fcMass_pos (J : Finset (Fin 2)) (t : ℝ) (i : Fin 2) : 0 < fcMass J t i := by
  unfold fcMass
  split <;> positivity

theorem fcMass_le (J : Finset (Fin 2)) (ht : 0 ≤ t) (i : Fin 2) : fcMass J t i ≤ 1 := by
  unfold fcMass
  split <;> simp [ht]

theorem fcFits_mono (hx : ∀ i, IsQuantumState (X i)) (h : FcFits X Y p)
    (hr : ∀ i, r i ≤ p i) : FcFits X Y r := by
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨Φ,fun i => ?_⟩
  have hh : (0:ℂ) ≤ ((p i - r i : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr (hr i)
  have hd := (Φ.apply_posSemidef (hx i).1).smul hh
  rw [Complex.ofReal_sub,sub_smul] at hd
  exact (loewnerLE_iff_le _ _).mpr (le_trans (sub_nonneg.mp (nonneg_iff_posSemidef.mpr hd))
    ((loewnerLE_iff_le _ _).mp (hΦ i)))

theorem fcAt_mono (hx : ∀ i, IsQuantumState (X i)) (h : FcAt X Y J s) (hst : s ≤ t) :
    FcAt X Y J t := by
  refine ⟨h.1.trans hst,fcFits_mono hx h.2 fun i => ?_⟩
  unfold fcMass
  split <;> simp [hst]

theorem fcLeast (h : ∃ t, FcAt X Y J t) :
    IsLeast {t | FcAt X Y J t} (fcCost X Y J) := by
  have he : IsClosed {t | FcAt X Y J t} := by
    have hc : Continuous (fcMass J) := by
      apply continuous_pi
      intro i
      by_cases hi : i ∈ J <;> simp [fcMass,hi] <;> fun_prop
    exact isClosed_Ici.inter ((fcFits_closed X Y).preimage hc)
  exact he.isLeast_csInf h ⟨0,fun _ ht => ht.1⟩

theorem fcCost_iff (hx : ∀ i, IsQuantumState (X i)) (h : ∃ z, FcAt X Y J z) (t : ℝ) :
    FcAt X Y J t ↔ fcCost X Y J ≤ t :=
  ⟨fun ht => (fcLeast h).2 ht,fcAt_mono hx (fcLeast h).1⟩

theorem fcCost_nonneg (h : ∃ z, FcAt X Y J z) : 0 ≤ fcCost X Y J := (fcLeast h).1.1

theorem fcZero (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    FcAt X Y J 0 ↔ Exact X Y := by
  have he : ∀ i, fcMass J 0 i = 1 := by simp [fcMass]
  constructor
  · rintro ⟨_,Φ,hΦ⟩
    refine ⟨Φ,fun i => binFlag_equal ⟨Φ.apply_posSemidef (hx i).1,?_⟩ (hy i) ?_⟩
    · rw [Φ.apply_trace,(hx i).2]
    · simpa only [he,Complex.ofReal_one,one_smul] using hΦ i
  · rintro ⟨Φ,hΦ⟩
    exact ⟨le_rfl,Φ,fun i => by rw [hΦ i,he,Complex.ofReal_one,one_smul,loewnerLE_iff_le]⟩

end QuantumCommon
