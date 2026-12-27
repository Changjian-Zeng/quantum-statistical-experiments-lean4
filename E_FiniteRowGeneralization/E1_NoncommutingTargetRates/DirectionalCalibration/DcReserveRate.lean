import DcReserveWords
import NeighborhoodRate

namespace DirectionalCalibration
open Matrix Finset QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder ENNReal

variable {I J D T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype T]

theorem reserve_near_slope (X : T → Sq I) (Y : T → Sq J)
    (hx : ∀ i, IsQuantumState (X i)) (hr : 0 < freeRate X Y) :
    ∃ q : ℕ, 0 < q ∧ NearSlope X Y (1/(q:ℝ)) := by
  obtain ⟨r,hr',hr''⟩ := exists_between hr
  have hf := (hr''.trans_le le_top).ne
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hr'.ne' hf)
  refine ⟨n+1,Nat.succ_pos _,near_slope_of_lt hx ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (ENNReal.ofReal_le_ofReal hn.le).trans_lt ((ENNReal.ofReal_toReal hf).trans_lt hr'')

omit [Fintype T] [DecidableEq D] [Nonempty D] in
theorem reserve_near_zero (B : T → Sq D) (f : D → T) (hB : ∀ d, B (f d) d d = 0)
    (δ : D → ℝ) (hδ : ∀ d, 0 < δ d) :
    ∀ᶠ Z in 𝓝 B, ∀ a, ∏ d, ‖Z (f d) a a‖ < ∏ d, δ d := by
  apply eventually_all.mpr
  intro a
  have h : Continuous (fun Z : T → Sq D => ∏ d, ‖Z (f d) a a‖) := by fun_prop
  refine (h.tendsto B).eventually (gt_mem_nhds (a := ∏ d, δ d) ?_)
  rw [Finset.prod_eq_zero (mem_univ a) (show ‖B (f a) a a‖ = 0 by rw [hB,norm_zero])]
  exact Finset.prod_pos fun d _ => hδ d

omit [Fintype T] in
theorem reserve_cross_near (X : T → Sq I) (hx : ∀ i, IsQuantumState (X i))
    (B : T → Sq D) (A : T → Set D) (hB : ∀ i d, d ∉ A i → B i d d = 0)
    (q : ℕ) (hq : 0 < q) (hr : NearSlope X B (1/(q:ℝ))) :
    ∀ U V, Crosses X U V → ∃ a, ∀ i ∈ U ∪ V, a ∈ A i := by
  classical
  rintro U V ⟨u,v,hu,hv,hne⟩
  by_contra! hbad
  choose f hf hg using hbad
  have hmem (d : D) : u ∈ LinearMap.range (X (f d)).mulVecLin ∨
      v ∈ LinearMap.range (X (f d)).mulVecLin :=
    (hf d).imp (hu _) (hv _)
  obtain ⟨δ,hδ,hforce⟩ := reserve_coordinate_floor (X ∘ f) (fun d => hx (f d)) u v hne hmem q
  have he := reserve_near_zero B f (fun d => hB _ _ (hg d)) δ hδ
  obtain ⟨Z,⟨_,z,⟨n,m,hn,⟨Φ,hΦ⟩,rfl⟩,hlt⟩,hz⟩ := (hr.and_eventually he).exists
  have hnm : n < q*m := by
    have h := (div_lt_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)).mp hlt
    rw [one_mul,mul_comm] at h
    exact_mod_cast h
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hnm
    omega
  obtain ⟨E,hE,hs,heq⟩ := QuantumErasure.effects_of_channel Φ
  obtain ⟨w,hw⟩ := hforce n m hnm.le E hE hs
  have hw' (d : D) : δ d ^ m ≤ ‖tensorPowerMat (Z (f d)) m w w‖ := by
    have h := hw d
    rw [heq,Function.comp_apply,hΦ] at h
    exact h
  obtain ⟨a,ha⟩ := reserve_word_product (Z ∘ f) δ hδ hm w hw'
  exact (hz a).not_ge ha

theorem reserve_common (X : T → Sq I) (Y : T → Sq J)
    (hx : ∀ i, IsQuantumState (X i)) (hr : 0 < freeRate X Y)
    (B : T → Sq D) (hread : Exact Y B)
    (A : T → Set D) (hB : ∀ i d, d ∉ A i → B i d d = 0) :
    ∀ U V, Crosses X U V → ∃ a, ∀ i ∈ U ∪ V, a ∈ A i := by
  obtain ⟨q,hq,hs⟩ := reserve_near_slope X Y hx hr
  exact reserve_cross_near X hx B A hB q hq (near_slope_push hs hread)

end DirectionalCalibration
