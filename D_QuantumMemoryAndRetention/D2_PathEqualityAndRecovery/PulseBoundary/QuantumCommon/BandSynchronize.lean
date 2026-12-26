import QuantumCommon.BandBlock

noncomputable section
namespace QuantumCommon
open Real

variable {n m R : ℕ} {p q x y η L M γ κ α₀ w H z s c T g B : ℝ}

/-- Per-source-block feasibility synchronizes across all blocks. The critical
    block depends on t, but not on the target block or the two tail offsets. -/
theorem band_top_of_block (hW : 1 ≤ √((n:ℝ)*w)) (hc : 0 ≤ c)
    (h : bandBlockChart n m p q x y η L M γ κ α₀ w H z s c T g B R) :
    bandTopChart n m p q x y η L M γ κ α₀ w H z s c T g B R := by
  obtain ⟨hR,Z,v,a,hZ,hZ',hz,hv,ha,ha',hblocks⟩ := h
  refine ⟨hR,Z,v,max (spinSlope p) (spinSlope q),a,w/32,hZ,hZ',hz,hv,
    le_max_left _ _,le_max_right _ _,ha,ha',by linarith,?_⟩
  intro t ht ht'
  obtain ⟨b,hb,hmin⟩ := band_window_min hW hZ hZ' (bandCap n p q x y w L t v c)
  obtain ⟨hA,_,htips⟩ := hblocks t ht ht' b hb
  refine ⟨bandCap n p q x y w L t v c b,(w/32)/w^3,α₀,
    le_rfl,hA,le_rfl,?_,htips⟩
  intro j hj
  obtain ⟨hh,hr,hδ,hM,hB,hL⟩ := (hblocks t ht ht' j hj).2.1
  exact ⟨hh,hr,hδ,hM,hB,(mul_le_mul_of_nonneg_left (hmin j hj) (by positivity)).trans hL⟩

theorem band_top_iff_block (hw : 0 ≤ w) (hW : 1 ≤ √((n:ℝ)*w)) (hc : 0 < c) (hκ : 0 ≤ κ) :
    bandTopChart n m p q x y η L M γ κ α₀ w H z s c T g B R ↔
    bandBlockChart n m p q x y η L M γ κ α₀ w H z s c T g B R :=
  ⟨band_block_of_top hw hc hκ, band_top_of_block hW hc.le⟩

end QuantumCommon
