import PairTail
import PairMerge

noncomputable section
namespace SpinPair
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped SegmentSupport GroupScales
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 2400000
variable {n m l M N : ℕ} {κ d δ J S T β C ε μ a b z p q c s : ℝ}
  {P : Fin M → Fin N → ℂ} {w : Fin M → ℝ} {f : Fin N → ℝ}

theorem tiles (X : Fin M → Fin N → ℂ) (T : ℝ) (hS : 0 < S) (i : Fin M) (j : Fin N) :
    tile (outside S T) (fun _ => S⁻¹) X i j + tile (inside S T) (outside S T) X i j =
      X i j - middle T X i j := by
  have sn : (S:ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  by_cases t : (i.val:ℝ) < T <;> by_cases u : (j.val:ℝ) < T <;>
    simp [tile,outside,inside,middle,mark,t,u,sn]

theorem panel {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ k, spinPairExact X Y p q c s k) (hl : l ≤ m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (g : Profile n ⌊ε*d⌋₊ κ d δ J S T)
    (gap : 8*δ ≤ gapFactor κ * min 1 (d/cubeSide n)) (size : δ ≤ 1/8)
    (h : Carrier p q c s μ δ l) (hμ : 0 < μ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ j, 0 ≤ f j)
    (lim₁ : ∀ i : Fin M, (i.val:ℝ) < T → w i ≤ factor β C d * μ)
    (lim₂ : ∀ j : Fin N, (j.val:ℝ) < T → f j ≤ factor β C d * μ)
    (j : Panel p q c s κ ε n d (share β C d M) (share β C d N) m w f P) :
    Delivered p q c s l w f P (1-2*δ) (3*share β C d M) (3*share β C d N) := by
  have pos : 0 ≤ factor β C d := mul_nonneg hC (exp_pos _).le
  have fst : 0 ≤ share β C d M := mul_nonneg (by positivity) pos
  have snd : 0 ≤ share β C d N := mul_nonneg (by positivity) pos
  rcases j with ⟨j,_,_⟩|⟨m₀,n₀,e,u,R,D,inst,ν,L,H,hw',mass,⟨grid⟩,nz,quo⟩
  · rw [show P = fun _ _ => 0 from funext fun i => funext (j i)]
    exact zero_response (by linarith) (alloc_nonneg hp hp' (by simp) (by positivity))
      (alloc_nonneg hq hq' (spin_turn_unit l hu) (by positivity))
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast g.size
  obtain ⟨le,bl⟩ := L.bounds hp hp' (show (1 : Spin m)ᴴ * 1 = 1 by simp)
  obtain ⟨ri,br⟩ := H.bounds hq hq' (spin_turn_unit m hu)
  obtain ⟨_,dec,mix,pp,_,_,cut,_,_,_,K,k,A,B,_,al,ar,cx,_⟩ :=
    RatioGrid.grid_joint_bound hn g.sharp he hb hC le_rfl hd le ri hw' mass grid nz quo
  letI : NeZero ⌊ε*d⌋₊ := ⟨pp.ne'⟩
  have pm (i : Fin M) (j : Fin N) :
      R i j ≤ exp (-(κ*d*sqrt ((i.val+(j.val:ℝ))/n))) := by
    apply (dec i j).trans
    have l := g.sharp
    have d := g.loss
    apply exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have row (i : Fin M) : R i 0 ≤ exp (-(κ*d*sqrt (i.val/(n:ℝ)))) := by
    simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using pm i 0
  have col (j : Fin N) : R 0 j ≤ exp (-(κ*d*sqrt (j.val/(n:ℝ)))) := by
    simpa only [Fin.val_zero,Nat.cast_zero,zero_add] using pm 0 j
  have tile₀ := tail_tile g le ri (fun i j => (mix i j).le) row col nz quo hw hf bl br
    (far_eligible _ _ _) (fun _ => Or.inr (Or.inl rfl) : Eligible S T (fun _ : Fin N => S⁻¹))
  have tile₁ := tail_tile g le ri (fun i j => (mix i j).le) row col nz quo hw hf bl br
    (near_eligible _ _ _) (far_eligible _ _ _)
  have out := merge tile₀ tile₁ (show δ+δ ≤ 2*δ by linarith) (X:=fun i j => P i j - middle T P i j)
    (tiles P T g.gain)
  have deliver := transport hx hy basis hl out
  have main := center hp hp' hq hq' hu fst snd hw hf hμ pos lim₁ lim₂
    (show (M:ℝ)*factor β C d ≤ share β C d M from le_rfl)
    (show (N:ℝ)*factor β C d ≤ share β C d N from le_rfl) h g.small
    (show 0 ≤ max (1/2) (R 0 0) by positivity)
    (by have d₀ := gap.trans cut; linarith only [d₀]) al ar cx
  apply widen hp hp' hq hq' hu (merge main deliver (by linarith) (X:=P)
    (fun i j => by ring)) <;> linarith

end SpinPair
