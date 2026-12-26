import QuantumCommon.WinDirect
import QuantumCommon.WinSpecNine

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K : ℕ} {c : ℝ}

theorem winPlain (hx : ∀ i, IsQuantumState (X i)) (hu : binFailure X < 1)
    (w : BinWitness X Y n m K c) (hk : K ≤ 8) :
    plainBlocks X Y (n + binFlagCount c (binFailure X)) m := by
  obtain ⟨H,D,E,W,A,B,Z,R,J,V,hA,hB,hJ,hV,hc,pre,post,hm,hi⟩ := w
  obtain ⟨R',hr,hr',hd⟩ := winDirect hJ hV hi hk
  have h := (binChannel_drop D E).apply_posSemidef hd
  rw [CPTPMap.apply_sub] at h
  have hdom := hm.add h
  rw [sub_add_sub_cancel] at hdom
  obtain ⟨T,hT,hd⟩ := binChannel_post (binChannel_drop D E) hA hB hc
    (hJ.trans hV.symm) hr hr' hdom
  have hT' := (hT Z).trans (binChannel_drop_iso hV Z)
  have he : Exact ![A,J*Z*Jᴴ] ![T.apply A,(CPTPMap.ofIsometry V hV).apply Z] := by
    refine ⟨T,fun i => ?_⟩
    fin_cases i
    · rfl
    · exact hT'
  have he' := exact_trans pre he
  have hin : ![X 0,X 1] = X := by funext i; fin_cases i <;> rfl
  obtain ⟨hE,hZ,hX,hq,hq'⟩ := binMiss_data (Z := X 1) (hx 0)
  have h₀ : IsQuantumState (T.apply A) :=
    ⟨T.apply_posSemidef hA.1,(T.apply_trace _).trans hA.2⟩
  have hf := binFlag_exact n (binFlagCount c (binFailure X)) (hx 0) (hx 1)
    hE hZ hX hq hq' hc ((binFlag_count _ hc hq hu).mpr le_rfl) h₀ hB hd
    (W := (CPTPMap.ofIsometry V hV).apply Z) (by rw [hin]; exact he')
  rw [hin] at hf
  exact exact_trans hf post

theorem winScreen_mono {H D W : Type} [Fintype H] [Fintype D] [DecidableEq H] [DecidableEq D]
    {A : Sq H} {R : Sq D} {J : Matrix H W ℂ} {L : Matrix D W ℂ}
    (h : BinScreen A R J L n) (hle : n ≤ m) : BinScreen A R J L m := by
  obtain ⟨ha,hr,a,b,r,hp,h₁,h₂,s,t,e⟩ := h
  exact ⟨ha,hr,a,b,r,hp,fun i => (h₁ i).trans hle,fun i => (h₂ i).trans hle,s,t,e⟩

/-- A width admits ordinary conversion on every normalized pure anchor
    task exactly through eight. -/
theorem winSharp (k : ℕ) :
    (∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      (A : Sq U) (B : Sq V) (J : Matrix U Unit ℂ) (L : Matrix V Unit ℂ),
      State A → State B → Jᴴ * J = 1 → Lᴴ * L = 1 → BinScreen A B J L k →
      Exact ![A,J*Jᴴ] ![B,L*Lᴴ]) ↔ k ≤ 8 := by
  constructor
  · intro h
    by_contra! hk
    obtain ⟨A,B,J,L,ha,hb,hj,hl,hs,hn⟩ := winSpec_nine
    exact hn (h _ _ A B J L ha hb hj hl (winScreen_mono hs (by omega)))
  · intro hk U V _ _ _ _ A B J L ha hb hj hl hs
    exact (binPure_iff ⟨ha.1.posSemidef,ha.2⟩ ⟨hb.1.posSemidef,hb.2⟩ hj hl).mpr
      (fun t ht => (winDirect_strict hj hl hs hk t ht).posSemidef)
end QuantumCommon
