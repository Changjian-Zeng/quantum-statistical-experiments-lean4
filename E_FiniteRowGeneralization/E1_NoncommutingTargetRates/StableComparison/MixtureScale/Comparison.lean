import MixtureScale.Base

namespace MixtureScale

variable {S : Set ℝ} {M : ℝ → ℝ → ℝ → ℝ}
variable (h : Laws S M)

theorem prob_half : (1/2 : ℝ) ∈ I := by constructor <;> norm_num
theorem prob_mid : (1/2 : ℝ) ∈ J := by constructor <;> norm_num

theorem prob_sub {p : ℝ} (hp : p ∈ I) : 1-p ∈ I :=
  ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

theorem prob_mix {p q r : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I) :
    (1-p)*q+p*r ∈ I := by
  have hn := (prob_sub hp).1
  constructor
  · exact add_nonneg (mul_nonneg hn hq.1) (mul_nonneg hp.1 hr.1)
  · linarith only [mul_le_mul_of_nonneg_left hq.2 hn,mul_le_mul_of_nonneg_left hr.2 hp.1]

namespace Laws
include h

theorem natural (n : ℕ) : (n:ℝ) ∈ S := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [Nat.cast_succ]; exact h.add _ ih _ h.one

theorem mono_fst {p x y z : ℝ} (hp : p ∈ I) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (le : x ≤ y) : M p x z ≤ M p y z := by
  rw [h.symm p hp x hx z hz,h.symm p hp y hy z hz]
  exact h.mono _ (prob_sub hp) _ hz _ hx _ hy le

/-- Both gains at a split increase with the difference of the endpoint values. -/
theorem gains {p a b c d : ℝ} (hp : p ∈ I)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (le : b-a ≤ d-c) :
    M p a b - a ≤ M p c d - c ∧ b - M p a b ≤ d - M p c d := by
  constructor
  · have lo := h.mono p hp _ (h.add _ ha _ hc) _ (h.add _ hb _ hc)
      _ (h.add _ hd _ ha) (by linarith)
    rw [h.shift p hp _ ha _ hb _ hc,add_comm a c,h.shift p hp _ hc _ hd _ ha] at lo
    linarith
  have hi := h.mono_fst hp (h.add _ hc _ hb) (h.add _ ha _ hd) (h.add _ hd _ hb)
    (by linarith)
  rw [h.shift p hp _ hc _ hd _ hb,add_comm d b,h.shift p hp _ ha _ hb _ hd] at hi
  linarith

theorem curve_mono {n : ℝ} (hn : n ∈ S) : MonotoneOn (fun p => M p 0 n) I := by
  intro p hp q hq hpq
  change M p 0 n ≤ M q 0 n
  by_cases qz : q = 0
  · rw [show p = q by linarith [hp.1]]
  have qpos := lt_of_le_of_ne hq.1 (Ne.symm qz)
  have hr : p / q ∈ I := ⟨div_nonneg hp.1 hq.1, (div_le_one qpos).mpr hpq⟩
  have e := h.segment _ hr 0 ⟨le_rfl,zero_le_one⟩ q hq _ h.zero n hn
  rw [h.left _ h.zero n hn,mul_zero,zero_add,div_mul_cancel₀ _ qz] at e
  have mem := h.mem q hq _ h.zero n hn
  have le := h.mono_fst hr h.zero mem mem (h.nonneg _ mem)
  rwa [e,h.same _ hr _ mem] at le

theorem curve_flat {n : ℝ} (hn : n ∈ S) : Flat (fun p => M p 0 n) := by
  intro p hp x hx a ha b hb e
  change M a 0 n = M b 0 n at e
  change M _ 0 n = M _ 0 n
  rw [← h.segment _ hp _ hx _ ha _ h.zero _ hn,e,h.segment _ hp _ hx _ hb _ h.zero _ hn]

theorem curve_mid {n : ℝ} (hn : n ∈ S) : MidOrder (fun p => M p 0 n) := by
  have f (q : ℝ) (hq : q ∈ I) (r : ℝ) (hr : r ∈ I) :
      M (1/2) (M q 0 n) (M r 0 n) = M ((q+r)/2) 0 n := by
    rw [h.segment _ prob_half _ hq _ hr _ h.zero _ hn]
    ring_nf
  intro a ha b hb c hc d hd e
  have u := h.gains prob_half (h.mem _ ha _ h.zero _ hn) (h.mem _ hb _ h.zero _ hn)
    (h.mem _ hc _ h.zero _ hn) (h.mem _ hd _ h.zero _ hn) e
  rw [f a ha b hb,f c hc d hd] at u
  exact u

end Laws
end MixtureScale
