import PinRevSpanFrequency
import PinTableAssemble
import PinOrdLimitTypical

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real PinOrd PinRev Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 2000000
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    {V W : Sq ((Fin n → D) × (Fin n → D))} {δ s c ρ β ε H : ℝ}

open WordFixed RegularBridge AnchorLift
open JointGrid (Packet)

theorem window_parameter (hd : 0 < δ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β ∧ 6*β ≤ δ ∧ (8+6*s)*β ≤ s*c ∧ -c+6*β < 0 := by
  have hb {r : ℝ} (hr : 0 < r) : Set.Iio r ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hb (show 0 < δ/6 by positivity),
    hb (show 0 < s*c/(8+6*s) by positivity), hb (show 0 < c/6 by positivity)] with β a b d e
  refine ⟨a,?_,?_,?_⟩
  · linarith only [show β < δ/6 from b]
  · rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 8+6*s)).mp d).le
  · linarith only [show β < c/6 from e]

theorem diff_word (asmb : Assemble) (adj : Adjust) {L : Type} {Y : Packet (Option L)}
    (p : (Y.val none).PosDef) (st : IsQuantumState (Y.val none)) : DiffWord Y := by
  let B := Y.val none
  let H := PinOrd.entropy p.1.eigenvalues
  refine ⟨H,?_⟩
  intro η δ s₀ he hd h₀
  obtain ⟨s,hs,h⟩ := exists_between (lt_min h₀ (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨hs₀,hu⟩ := lt_min_iff.mp h
  obtain ⟨ρ,hr,ru,fix⟩ := adj η he
  obtain ⟨c,hc,w⟩ := window_claim st p H hs hu (show 0 < δ/3 by positivity)
  obtain ⟨β,win,hb,bd,bc,cn⟩ := (w.and (window_parameter hd hc hs)).exists
  obtain ⟨ε₀,hε₀,typ⟩ := typical p st.2 hb
  let ε := min β (ε₀/2)
  have eb : ε ≤ β := min_le_left _ _
  have et : ε-ε₀ < 0 := by linarith [show ε ≤ ε₀/2 from min_le_right _ _]
  have cs : -c*s/(1+2*s) < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hs) (by positivity)
  refine ⟨ε,lt_min hb (half_pos hε₀),?_⟩
  filter_upwards [win,typ,window_decay et hr,window_decay (neg_neg_of_pos hε₀) hr,
    window_decay cn hr,window_decay cs hr] with n vw tq u z d e σ hσ cap
  obtain ⟨Q,E,q,eig,inv,bq,cq,low⟩ := tq
  have f : Compression n H β Q := ⟨q.hermitian,q.square,inv,cq⟩
  obtain ⟨V,hV,sl⟩ := vw Q f
  obtain ⟨G,pw⟩ := power_window (tensorPowerMat_posDef p n) eig q.toProjector
    (inv B) (cq B st) hs hu hb
  have qe := q.toProjector.product eig.toProjector (eig.center Q (inv B))
  have t := window_trace (tensorPowerMat_isQuantumState st n) hσ qe cap low u
  obtain ⟨W,R,vw,data⟩ := asmb (B:=B) (H:=H) p st hb hs hu hc hr ru eb bd bc d e
    q.toProjector eig f bq pw hV sl hσ cap ((sub_le_sub_left z 1).trans low) t
  obtain ⟨x,a,b,l,r,g⟩ := fix data
  exact ⟨_,inferInstance,unravel (x • W),s,hs,hs₀,a,b,l,r,g,window_frequency hV vw x⟩

end StateWindow
#print axioms StateWindow.window_parameter
#print axioms StateWindow.diff_word
