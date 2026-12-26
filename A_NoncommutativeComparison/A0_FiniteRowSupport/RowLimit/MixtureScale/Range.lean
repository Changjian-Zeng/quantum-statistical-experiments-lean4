import MixtureScale.Comparison
import MixtureScale.Flat
import MixtureScale.Continuity

namespace MixtureScale

variable {S : Set ℝ} {M : ℝ → ℝ → ℝ → ℝ}

def MinRule (S : Set ℝ) (M : ℝ → ℝ → ℝ → ℝ) :=
  ∀ p ∈ J, ∀ x ∈ S, ∀ y ∈ S, M p x y = min x y

def MaxRule (S : Set ℝ) (M : ℝ → ℝ → ℝ → ℝ) :=
  ∀ p ∈ J, ∀ x ∈ S, ∀ y ∈ S, M p x y = max x y

def FullScale (S : Set ℝ) (M : ℝ → ℝ → ℝ → ℝ) :=
  (∀ x : ℝ, 0 ≤ x → x ∈ S) ∧
  (∀ n : ℝ, 1 ≤ n → StrictMonoOn (fun p => M p 0 n) I) ∧
  (∀ n : ℝ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ n → ∃ p ∈ I, M p 0 n = x)

theorem closed_prob {p : ℝ} (hp : p ∈ J) : p ∈ I := ⟨hp.1.le,hp.2.le⟩

theorem open_sub {p : ℝ} (hp : p ∈ J) : 1-p ∈ J :=
  ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩

namespace Laws
variable (h : Laws S M)
include h

theorem covers {n : ℝ} (hn : n ∈ S) (inc : StrictMonoOn (fun p => M p 0 n) I)
    {x : ℝ} (hx : 0 ≤ x) (le : x ≤ n) : ∃ p ∈ I, M p 0 n = x := by
  have c := MixtureScale.continuous inc (h.curve_mid hn)
  have l : M 0 0 n ≤ x := (h.left _ h.zero _ hn).trans_le hx
  have r : x ≤ M 1 0 n := le.trans_eq (h.right _ h.zero _ hn).symm
  exact intermediate_value_Icc zero_le_one c ⟨l,r⟩

theorem larger (x : ℝ) : ∃ n ∈ S, 1 ≤ n ∧ x ≤ n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 x)
  exact ⟨n,h.natural n,(le_max_left _ _).trans hn.le,(le_max_right _ _).trans hn.le⟩

theorem triple {n : ℝ} (hn : n ∈ S) :
    StrictMonoOn (fun p => M p 0 n) I ∨
    (∀ p ∈ J, M p 0 n = 0) ∨ (∀ p ∈ J, M p 0 n = n) := by
  simpa only [h.left 0 h.zero n hn,h.right 0 h.zero n hn] using
    flat_cases (h.curve_mono hn) (h.curve_flat hn) (h.curve_mid hn)

theorem interior {n : ℝ} (hn : n ∈ S) (big : 1 ≤ n)
    (inc : StrictMonoOn (fun p => M p 0 n) I) :
    0 < M (1/2) 0 1 ∧ M (1/2) 0 1 < 1 := by
  obtain ⟨q,hq,e⟩ := h.covers hn inc zero_le_one big
  have qp : 0 < q := lt_of_le_of_ne hq.1 (by
    intro a
    rw [← a,h.left 0 h.zero _ hn] at e
    exact zero_ne_one e)
  have hm : q/2 ∈ I := ⟨by linarith,by linarith [hq.2]⟩
  have rel : M (1/2) 0 1 = M (q/2) 0 n := by
    have r := h.segment _ prob_half 0 ⟨le_rfl,zero_le_one⟩ q hq _ h.zero _ hn
    rw [h.left _ h.zero _ hn,e,show (1-1/2)*0+1/2*q = q/2 by ring] at r
    exact r
  rw [rel]
  exact ⟨(h.left _ h.zero _ hn).symm.trans_lt
    (inc ⟨le_rfl,zero_le_one⟩ hm (by linarith)),(inc hm hq (by linarith)).trans_eq e⟩

theorem full (inc : StrictMonoOn (fun p => M p 0 1) I) : FullScale S M := by
  have v := h.interior h.one le_rfl inc
  have big (n : ℝ) (hn : n ∈ S) (le : 1 ≤ n) : StrictMonoOn (fun p => M p 0 n) I := by
    have g := h.gains prob_half h.zero h.one h.zero hn (by linarith)
    rcases h.triple hn with k|k|k
    · exact k
    · linarith only [v.1,g.1,k _ prob_mid]
    linarith only [v.2,g.2,k _ prob_mid]
  have all (x : ℝ) (hx : 0 ≤ x) : x ∈ S := by
    obtain ⟨n,hn,le,u⟩ := h.larger x
    obtain ⟨p,hp,eq⟩ := h.covers hn (big n hn le) hx u
    exact eq ▸ h.mem p hp 0 h.zero n hn
  have grow (n : ℝ) (hn : 1 ≤ n) := big n (all n (zero_le_one.trans hn)) hn
  exact ⟨all,grow,fun n hn _ => h.covers (all n (zero_le_one.trans hn)) (grow n hn)⟩

theorem minimum (eq : M (1/2) 0 1 = 0) : MinRule S M := by
  have rule (p : ℝ) (hp : p ∈ J) (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S)
      (le : x ≤ y) : M p x y = x := by
    obtain ⟨n,hn,lb,ub⟩ := h.larger (y-x)
    have a : M p 0 n = 0 := by
      rcases h.triple hn with k|k|k
      · exact ((h.interior hn lb k).1.ne' eq).elim
      · exact k _ hp
      have u := h.gains prob_half h.zero h.one h.zero hn (by linarith)
      linarith only [u.2,k _ prob_mid,eq]
    have l := h.mono p (closed_prob hp) _ hx _ hx _ hy le
    rw [h.same _ (closed_prob hp) _ hx] at l
    have u := h.gains (closed_prob hp) hx hy h.zero hn (by linarith)
    linarith only [u.1,a,l]
  intro p hp x hx y hy
  rcases le_total x y with le|le
  · exact (rule _ hp _ hx _ hy le).trans (min_eq_left le).symm
  rw [h.symm p (closed_prob hp) _ hx _ hy,rule _ (open_sub hp) _ hy _ hx le,min_eq_right le]

theorem maximum (eq : M (1/2) 0 1 = 1) : MaxRule S M := by
  have rule (p : ℝ) (hp : p ∈ J) (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S)
      (le : x ≤ y) : M p x y = y := by
    obtain ⟨n,hn,lb,ub⟩ := h.larger (y-x)
    have a : M p 0 n = n := by
      rcases h.triple hn with k|k|k
      · exact ((h.interior hn lb k).2.ne eq).elim
      · have u := h.gains prob_half h.zero h.one h.zero hn (by linarith)
        linarith only [u.1,k _ prob_mid,eq]
      exact k _ hp
    have l := h.mono_fst (closed_prob hp) hx hy hy le
    rw [h.same _ (closed_prob hp) _ hy] at l
    have u := h.gains (closed_prob hp) hx hy h.zero hn (by linarith)
    linarith only [u.2,a,l]
  intro p hp x hx y hy
  rcases le_total x y with le|le
  · exact (rule _ hp _ hx _ hy le).trans (max_eq_right le).symm
  rw [h.symm p (closed_prob hp) _ hx _ hy,rule _ (open_sub hp) _ hy _ hx le,max_eq_left le]

theorem cases_scale : MinRule S M ∨ MaxRule S M ∨ FullScale S M := by
  rcases h.triple h.one with k|k|k
  · exact .inr (.inr (h.full k))
  · exact .inl (h.minimum (k _ prob_mid))
  exact .inr (.inl (h.maximum (k _ prob_mid)))

end Laws
end MixtureScale
