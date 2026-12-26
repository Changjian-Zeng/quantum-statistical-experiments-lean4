import QuantumCommon.IndexDegreeGrid
import QuantumCommon.IndexEntireFrameHalf
import QuantumCommon.IndexBasic

/-! On normalized faithful pairs the endpoint values require no test. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {A B : Sq I} {C D : Sq J}

theorem indexProfile_ends (ha : State A) (hb : State B) :
    commonProfile A B 0 = 1 ∧ commonProfile A B 1 = 1 := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha.1 hb.1
  obtain ⟨e,f⟩ := colMass_sums ha.2 hb.2 ea eb
  rw [profile_faithful_coordinates hv hd ea eb (by constructor <;> norm_num : (0:ℝ) ∈ Set.Icc 0 1),
      profile_faithful_coordinates hv hd ea eb (by constructor <;> norm_num : (1:ℝ) ∈ Set.Icc 0 1)]
  simp [pressure,Real.exp_log,hd,e,f]

omit [DecidableEq I] [DecidableEq J] in
theorem indexSum_match {w a : I → ℝ} {v b : J → ℝ}
    (h : ∀ x, (∑ i with a i = x, w i) = ∑ j with b j = x, v j)
    (f : ℝ → ℝ) : ∑ i, w i * f (a i) = ∑ j, v j * f (b j) := by
  let u := Finset.univ.image a ∪ Finset.univ.image b
  have e {K : Type} [Fintype K] (c d : K → ℝ) (hd : ∀ k, d k ∈ u) :
      ∑ x ∈ u, (∑ i with d i = x, c i) * f x = ∑ i, c i * f (d i) := by
    simp only [Finset.sum_mul,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [hd]
  rw [← e w a (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    ← e v b (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  simp only [h]

omit [DecidableEq I] [DecidableEq J] in
theorem indexSum_inclusive (w a : I → ℝ) (v b : J → ℝ) (N : ℕ) (hN : 0 < N)
    (hcard : Fintype.card I + Fintype.card J ≤ N+1)
    (h : ∀ n : ℕ, n ≤ N → indexCurve w a ((n:ℝ)/N) = indexCurve v b ((n:ℝ)/N))
    (x : ℝ) : (∑ i with a i = x, w i) = ∑ j with b j = x, v j := by
  let c := ((↑(N+1:ℕ) : ℝ) / N)
  have hc : 0 < c := by unfold c; positivity
  have e := indexSum_weight_eq_on_grid w (fun i => a i * c) v (fun j => b j * c)
    (N+1) (by omega) hcard
  have h1 (n : ℕ) (hn : n < N+1) :
      indexCurve w (fun i => a i * c) ((n:ℝ)/(↑(N+1:ℕ))) =
      indexCurve v (fun j => b j * c) ((n:ℝ)/(↑(N+1:ℕ))) := by
    have he : c * ((n:ℝ)/(↑(N+1:ℕ))) = n / (N:ℝ) := by
      unfold c
      field_simp
    simpa only [indexCurve,mul_assoc,he] using h n (by omega)
  have hmul (z : ℝ) : z*c = x*c ↔ z = x := ⟨mul_right_cancel₀ hc.ne', fun e => by rw [e]⟩
  simpa only [hmul] using e h1 (x*c)

theorem indexProfile_samples (ha : State A) (hb : State B)
    (hc : State C) (hd : State D) (N : ℕ) (hN : 0 < N)
    (hcard : Fintype.card I + Fintype.card J ≤ N+1)
    (h : ∀ n : ℕ, 0 < n → n < N →
      commonProfile A B ((n:ℝ)/N) = commonProfile C D ((n:ℝ)/N)) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile A B t = commonProfile C D t := by
  obtain ⟨w,a,_,_,hx⟩ := profile_index_frame ha.1 hb.1 ha.2 hb.2
  obtain ⟨v,b,_,_,hy⟩ := profile_index_frame hc.1 hd.1 hc.2 hd.2
  have hg : ∀ n : ℕ, n ≤ N → indexCurve w a ((n:ℝ)/N) = indexCurve v b ((n:ℝ)/N) := by
    intro n hn
    have hp : 0 < (N:ℝ) := by positivity
    have hs : (n:ℝ)/N ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hn)⟩
    rw [indexCurve,indexCurve,← hx _ hs,← hy _ hs]
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · simp only [Nat.cast_zero,zero_div,(indexProfile_ends ha hb).1,(indexProfile_ends hc hd).1]
    rcases hn.eq_or_lt with rfl|hl
    · rw [div_self hp.ne',(indexProfile_ends ha hb).2,(indexProfile_ends hc hd).2]
    exact h n hn' hl
  intro t ht
  rw [hx t ht,hy t ht]
  exact indexSum_match (indexSum_inclusive w a v b N hN hcard hg) (fun x => Real.exp (x*t))

end QuantumCommon
