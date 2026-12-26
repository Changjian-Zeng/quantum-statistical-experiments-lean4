import QuantumCommon.AtCross
import QuantumCommon.AtThreshold
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}
open Filter

def atValue (Z : Fin 2 → Sq I) : ℝ → ℝ → ℝ := by
  classical
  exact if h : ∃ X, AtRead Z X then h.choose else fun _ _ => 0

theorem atValue_read (hZ : ∀ i, IsQuantumState (Z i)) (hz : Z 0 * Z 1 ≠ 0) :
    AtRead Z (atValue Z) := by
  have h := atRead_exists hZ hz
  rw [atValue,dite_eq_left h]
  exact h.choose_spec

theorem atRead_small (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ K : ℕ, 0 < K → K ≤ ((n+1)^(d ^ 2))^3 → 2*log K ≤ n*ε := by
  filter_upwards [eventually_gt_atTop 0,atAngle_log 1 d he] with n hn h'
  refine ⟨hn,fun K hk hb => ?_⟩
  rw [mul_comm (n:ℝ) ε]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp (h' K hk (by simpa using hb))

theorem AtRead.nonneg (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ X u v := by
  by_contra! h
  obtain ⟨n,hn,hk⟩ := (atRead_small (Fintype.card I) (show 0 < -X u v/2 by linarith)).exists
  obtain ⟨D,fi,ne,s,P,E,a,c,ht,hc,hb⟩ := hx n hn
  obtain ⟨g,hg⟩ := (hb u v hu hv).2
  have e := ht.entry_nonneg (fcBlock_state hZ n) hu.1 hv.1 g
  unfold atEntry at e
  have h' := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < n) h
  linarith only [hk _ Fintype.card_pos hc,e,hg,h']

theorem AtRead.le (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X) (hy : AtRead Z T)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    X u v ≤ T u v := by
  by_contra! h
  obtain ⟨n,hn,hk⟩ := (atRead_small (Fintype.card I) (show 0 < (X u v - T u v)/3 by linarith)).exists
  obtain ⟨D,fi,ne,s,P,E,a,c,ht,hc,hb⟩ := hx n hn
  obtain ⟨J,fj,nj,t,Q,F,b,d,ht',hc',hb'⟩ := hy n hn
  obtain ⟨j,hj⟩ := (hb' u v hu hv).2
  obtain ⟨g,hg⟩ := atCross hZ ht' ht hu hv hn j
  rw [div_self (by positivity : (n:ℝ) ≠ 0),one_mul] at hg
  unfold atEntry at hg
  have hp := mul_lt_mul_of_pos_left h (by positivity : (0:ℝ)<n)
  linarith only [hg,hj,(hb u v hu hv).1 g,hp,hk _ Fintype.card_pos hc,hk _ Fintype.card_pos hc']

theorem AtRead.unique (hZ : ∀ i, IsQuantumState (Z i)) (hx : AtRead Z X) (hy : AtRead Z T)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    X u v = T u v :=
  le_antisymm (hx.le hZ hy hu hv) (hy.le hZ hx hu hv)

end QuantumCommon
