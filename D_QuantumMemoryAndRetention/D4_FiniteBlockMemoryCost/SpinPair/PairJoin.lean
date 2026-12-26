import PairCut
import PairPanel
import PairCost

noncomputable section
namespace SpinPair
open Real Matrix BlockDiagMemory QuantumCommon SpinGrouped SpinLattice GroupScales
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2400000

variable {n m l : ℕ} {κ d δ J S T β C ε μ p q c s L : ℝ}
    {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    {e : Cut n p L} {f : Cut n q L}

theorem core (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ k, spinPairExact X Y p q c s k) (hl : l ≤ m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (he : 0 < ε) (hb : 0 < β) (hC : 0 ≤ C)
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (diff : d = ((n-m:ℕ):ℝ))
    (g : Profile n ⌊ε*d⌋₊ κ d δ J S T)
    (gap : 8*δ ≤ gapFactor κ * min 1 (d/cubeSide n)) (size : δ ≤ 1/8)
    (h : Carrier p q c s μ δ l) (hμ : 0 < μ)
    (row : Good p L T (factor β C d * μ) e) (col : Good q L T (factor β C d * μ) f)
    (near : e.Near f c s κ ε β C m) :
    Delivered p q c s l (weight p ∘ e.embed) (weight q ∘ f.embed) (e.core f c s)
      (1-2*δ) (3 * slack n d β C 6) (3 * slack n d β C 6) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast g.size
  refine widen hp hp' hq hq' hu ?_ (share_cap e.embed hn g.sharp hb hC hd)
    (share_cap f.embed hn g.sharp hb hC hd)
  unfold Delivered
  rw [← allocation_sum,← allocation_sum]
  unfold Cut.core component
  apply block_response (I:=e.Part) (J:=f.Part)
  intro b
  apply pad_response (by linarith)
  subst d
  exact panel hx hy basis hl hp hp' hq hq' hu he hb hC hd g gap size h hμ
    (fun i => (weight_pos hp hp' _).le) (fun j => (weight_pos hq hq' _).le)
    (row b) (col b) (near b)

def full (e : Cut n p L) (f : Cut n q L) (c s : ℝ) (x : e.Domain) (y : f.Domain) :=
  spinTurn c s n (e.embed x) (f.embed y)

theorem outside_response (e : Cut n p L) (f : Cut n q L)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hm : 0 < m) (hmn : m ≤ n) (hk : 0 < κ)
    (hb : 0 < β) (hC : 0 ≤ C) (diff : d = ((n-m:ℕ):ℝ))
    (hd : scaleStart κ ε β C 6 0 * log ((n:ℝ)+1) ≤ d)
    (low : 1 + log (n:ℝ) ≤ β*d) (far : e.Far f c s β C m) :
    Delivered p q c s m (weight p ∘ e.embed) (weight q ∘ f.embed)
      (fun i j => full e f c s i j - e.core f c s i j)
      (slack n d β C 6) (slack n d β C 6) (slack n d β C 6) := by
  subst d
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (hm.trans_le hmn)
  have h (x : e.Domain) (y : f.Domain) :
      ‖e.residual f c s m x y‖ ≤ factor (2*β) C ((n-m:ℕ):ℝ) := by
    by_cases j : spinTurn c s n (e.embed x) (f.embed y) = e.core f c s x y
    · simp only [Cut.residual,remainder,j,sub_self,zero_div,norm_zero]
      exact mul_nonneg hC (exp_pos _).le
    exact (e.residual_bound f far x y j).2
  apply remote hp hp' hq hq' hu hn hm hmn hk hb hC hd
    (scale_cells e.embed _ hp hp' hm hmn low h)
    (scale_cells f.embed (fun j i => e.residual f c s m i j) hq hq' hm hmn low (fun j i => h i j))
  intro x y
  simp only [full,Cut.residual,remainder,Function.comp_apply]
  by_cases j : spinTurn c s n (e.embed x) (f.embed y) = e.core f c s x y
  · simp [j]
  exact (div_mul_cancel₀ _ (e.residual_bound f far x y j).1).symm

theorem final_channel (hx : IsQuantumState X) (hy : IsQuantumState Y)
    (basis : ∀ k, spinPairExact X Y p q c s k)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hn : 0 < n) (err : exp (-(n:ℝ)*L) ≤ 1/2)
    (realized : Delivered p q c s l (weight p ∘ e.embed) (weight q ∘ f.embed)
      (full e f c s) 1 (1/2) (1/2)) :
    spinOriginal X Y hx hy n l 2 (fun _ => exp (-(n:ℝ)*L)) := by
  rw [spin_original_iff,spin_pair_task basis]
  refine transmission hp hp' hq hq' hu (exp_pos _).le (R:=fun _ _ => 0)
    (a:=scale l ∘ e.embed) (b:=scale l ∘ f.embed)
    realized (by simp [full]) (by simp) (by simp) ?_ ?_
  · exact ⟨standard_cutoff hp hp' hn e.covers,0,le_rfl,by simpa using (by linarith :
      (1:ℝ)/2 ≤ 1-exp (-(n:ℝ)*L)),by simp⟩
  exact ⟨standard_cutoff hq hq' hn f.covers,0,le_rfl,by simpa using (by linarith :
    (1:ℝ)/2 ≤ 1-exp (-(n:ℝ)*L)),by simp⟩

end SpinPair
