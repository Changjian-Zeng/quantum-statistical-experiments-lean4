import CtFlow
import CtTrimStage
import CtTrimFinal
import CtResetRestore
import CtMartLimit
import CtFinishBlocks

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open DirectionalCalibration
open scoped Matrix.Norms.L2Operator Classical

variable [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty J]

theorem central_blocks (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hi : Function.Injective X) (hc : Central Y)
    {r₀ r β : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) (hf : ENNReal.ofReal r < freeRate X Y)
    (hβ : 0 < β) : EffBlock X Y r₀ r β := by
  have hpos := (ENNReal.ofReal_pos.mpr (hr₀.trans hr)).trans hf
  have ho := positive_support hx hy hpos
  obtain ⟨D,f,e,hD,B,hb⟩ := slots_exist hc
  obtain ⟨c,hc',hw⟩ := directional_report hx hi hβ
  obtain ⟨C,hC,b₀,hstage⟩ := make_stage hx hpos hb
  obtain ⟨b,_,H,D₀,hH,hD₀,hrestore⟩ := restore_words (Y := Y) (D := D) hx hi
  obtain ⟨K,κ,hK,hκ,hcal⟩ := fixed_calibration hx hi hy ho
  obtain ⟨s,t,hs,hsr,_,hparam⟩ := martingale_parameters hr₀ hr hc' (Fintype.card_pos (α := D))
  refine ⟨s,hs,hsr,K,hK,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hκ)] with d hd hd'
  have hd0 : 0 < d := hd
  obtain ⟨σ,hσ,γ,p,hγ,hγ',hp,hprep⟩ := prepare_slots hb hy hd0
  have hp' : p ≤ 1 := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hprep.exists
    exact prep_lower h
  have hg : 0 < γ/D₀ := div_pos hγ (by linarith)
  have hg' : γ/D₀ ≤ 1 := (div_le_one (by linarith : 0 < D₀)).mpr (by linarith)
  obtain ⟨ε,⟨z,π,ρ,V,h,hdist⟩,hpar⟩ :=
    (hprep.and (hparam C p (γ/D₀) H hC hp hp' hg hg' hH)).exists
  have hmixed : 1-ε ∈ Set.Ioo (0:ℝ) 1 := by
    have he := h.small
    constructor <;> linarith [he.1,he.2]
  have hnoisy := noisy_blocks hx hy hσ (hr₀.trans hr).le hf ⟨1-ε,hmixed⟩
  refine ⟨b+b₀,?_⟩
  filter_upwards [hpar,hnoisy,hw,eventually_ge_atTop 1] with n hpar' hm hw' hn
  let m := ⌊r*n⌋₊
  let k := ⌊s*n⌋₊
  let l := ⌊t*n⌋₊
  obtain ⟨hkm,hrare,δ,ξ,hδ,hξ,hcst,hsz,_,hξ',hsmall,hmargin,hfail⟩ := hpar'
  obtain ⟨w,hnn,hsum,hsucc,hdir,hreport⟩ := hw'
  let A : (Unit ⊕ T) → Set D := Sum.elim (fun _ => ∅) (fun i => {a | B a * Y i ≠ 0})
  have hA (i j : T) (hij : w i (.inr j) ≠ 0) : A (.inr j) ⊆ A (.inr i) :=
    range_slots Y B (ho _ _ (hdir _ _ hij))
  choose S hS using fun a => pick_exists (A a) hkm
  obtain ⟨R,hR⟩ := frequent_exists (D := D) m k l hrare
  choose F hF using fun a => hstage h (k := k) (l := l) hn hm hδ hξ hcst hsz hξ' (A a) (S a) R hR
  have hz := report_states hx hreport b₀ n
  obtain ⟨L,hcomplete,hfixed,htr,herr⟩ := word_flow h hp hp' (A := A) rfl (fun _ _ => Iff.rfl)
    hS hF w hnn hsum hz hA (Real.exp_pos _).le hsucc hξ.le hξ' hfail hmargin
  have hex := hrestore hb h hγ hγ' hp k _ _ L hz hcomplete hfixed htr
    (fun i u _ => (herr i u).trans ((show 16*ξ ≤ 32*ξ by linarith).trans hsmall))
  obtain ⟨a,ha,hfix⟩ := hcal V d hd0.le hd'.le h.valid (fun i => (h.support i).le)
    (fun i => by rw [norm_sub_rev]; exact hdist i) k
  exact ⟨a,ha,close_blocks hx hreport hex hfix⟩

end CentralTargetRates
