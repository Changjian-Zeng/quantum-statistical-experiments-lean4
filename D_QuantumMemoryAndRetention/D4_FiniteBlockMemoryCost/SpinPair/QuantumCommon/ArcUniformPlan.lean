import QuantumCommon.BandChart

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

set_option maxHeartbeats 1250000 in
theorem arc_uniform_plan {p q x y η : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hη : 0 < η) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
    ∀ γ κ α₀ c : ℝ, 0 < γ → 0 ≤ κ → α₀ < 1/2 → 0 < c →
    ∃ (R : ℕ) (P : ℝ), 16384 ≤ P ∧
    ∀ {n m l : ℕ} {w H z s T : ℝ} {ε : Bool → ℝ} {t : Fin l → ℝ},
    0 < m → n ≤ 2*m → m ≤ n → 1 ≤ w → P*w^3 ≤ n →
    bandGrid z H s w t → (∀ i, 0 ≤ ε i) → (∀ i, ε i ≤ exp (-T)) →
    bandChart n m p q x y η L M γ κ α₀ w H z s c T R →
    bandPlan n m p q x y t (s*w) c ε := by
  have hρ : max (p/(1-p)) (q/(1-q)) < 1 := by
    apply max_lt
    · exact (div_lt_one (by linarith)).mpr (by linarith)
    · exact (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨L,M,hL,hM,hspot⟩ := band_spot hx hy hu hη
  refine ⟨L,M,hL,hM,?_⟩
  intro γ κ α₀ c hg hk ha hc
  obtain ⟨R,P,hP,htest⟩ := band_uniform hρ hg hk ha hc
  refine ⟨R,P,hP,?_⟩
  intro n m l w H z s T ε t hm hn hmn hw hsize ht hε hT h
  obtain ⟨Z,v,d,a,K,hZ,hZ',hz,hv,hpK,hqK,h₀,h₁,hK,hfit,h⟩ := h
  obtain ⟨b,hb,hB,_,u,hU⟩ := source_spin_labels (hm.trans_le hmn) hw hZ hZ'
  have hw' := zero_le_one.trans hw
  have hpos : 1 ≤ √((m:ℝ)*w) := by
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hm : 1 ≤ (m:ℝ)) hw)
  have hB' : √((m:ℝ)*w) ≤ 2*b := by
    linarith only [hB,Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hmn : (m:ℝ) ≤ n) hw')]
  choose A J α hA using fun i => h (t i) (ht.1 i).1 (ht.1 i).2
  refine ⟨b,hb,u,z,H,v,w,d,a,A,R,ht.1,hw,hpK,hqK,h₀,h₁,?_,
    band_fits u hp hp' hw (fun i => (hfit _ (hU i)).1),
    band_fits u hq hq' hw (fun i => (hfit _ (hU i)).2),?_,?_⟩
  · intro i
    have : 0 < n := hm.trans_le hmn
    have : 0 < w := lt_of_lt_of_le zero_lt_one hw
    exact lt_of_lt_of_le (by positivity) (hA i).2.1
  · intro i k j j' hj hj'
    exact hspot hw' ((hA k).2.2.2.1 (u i) (hU i) j j'
      ⟨Nat.le_of_lt_succ j.isLt,hj⟩ ⟨Nat.le_of_lt_succ j'.isLt,hj'⟩)
  · intro i
    obtain ⟨hJ,hA',hα,_,hwins⟩ := hA i
    exact htest (le_max_left _ _) (le_max_right _ _) hn hmn hb hpos hB'
      hw hK hsize hJ hA' hα hε hT ((ht.1 i).2.trans hz) hv hwins

end QuantumCommon

