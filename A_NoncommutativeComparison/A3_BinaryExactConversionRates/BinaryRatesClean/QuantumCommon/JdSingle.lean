import QuantumCommon.JdCompress
import QuantumCommon.JdRepairPacket
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

/-- One finite spectrum and one joint success certificate give an exact
strictly faster block, as well as exact delivery for every large length. -/
theorem jdSingle [Nonempty U] {z : Fin 2 → U → ℂ} {a L r : ℝ} {v b j : ℕ}
    (hx : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (ha : 0 < a) (h : Exact Z (ternary (exp (-a)) (exp (-a))))
    (hl : 0 ≤ L) (hg : JdCompressed Z Y z n b L)
    (hj : log (1+L)/a ≤ (j:ℝ)) (hv : v ≤ b)
    (hs : JdRepairSpectrum (fun i => fcBlock (fun l => vecProj (z l)) M i ⊗ₖ
        fcBlock Z (P*(n+j)) i) (fcBlock Y (P*v)))
    (hn : 0 < n+j) (hp : 0 < P) (hr : 0 ≤ r)
    (ht : r*((P:ℝ)+M)*(↑(n+j) : ℝ) < P*(v:ℝ)) :
    (∃ x y : ℕ, 0 < x ∧ plainBlocks Z Y x y ∧ r < (y:ℝ)/x) ∧
      EventuallyFloor (plainBlocks Z Y) r := by
  have hw i := jdGram_ray_state (hz i)
  have hd := jdCompressed_read hx hz hl hg ha h hj
  have he := jdRead_post hd (discard_power Y (fun i => (hy i).2) hv)
  have hq := jdRepair_packet hx hw hs
  obtain ⟨k,hk,he'⟩ := jdSlope hn hp hr ht
  exact ⟨⟨_,_,hk,jdPlain hx hy hw he hq hp k,he'⟩,
    jdRate hx hy hw he hq hn hp hr ht⟩

theorem jdRatio_wider {a v c : ℕ} {r : ℝ}
    (hm : 0 < M) (hc : c*M ≤ P) (hr : 0 ≤ r)
    (ht : r*(↑(c*M)+M)*a < ↑(c*M)*(v:ℝ)) :
    r*((P:ℝ)+M)*a < P*(v:ℝ) := by
  have hx : 0 < (↑(c*M) : ℝ) := by
    by_contra! h
    have he : (↑(c*M):ℝ) = 0 := le_antisymm h (by positivity)
    rw [he,zero_mul] at ht
    exact (not_lt.mpr (by positivity)) ht
  have hu : r*a < v := by
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith only [ht,show 0 ≤ r*M*a by positivity]
  have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (↑(c*M):ℝ) ≤ P)
    (sub_nonneg.mpr hu.le)
  linarith only [hd,ht]

end QuantumCommon
