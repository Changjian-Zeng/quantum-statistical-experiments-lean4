import QuantumSpectral.RegRenyi

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

variable {C G : Space d} {r : ℝ}

/-- At order one any divergence value gives the same score. -/
def starScore (G M : Space d) (r α : ℝ) : EReal := by
  classical
  exact (↑((α-1)/α) : EReal) * ((r:EReal) -
    if matPosRpow G 0 * M = M then (finiteStar M G α : EReal) else ⊤)

theorem order_one_any (r : ℝ) (D : EReal) :
    (↑(((1:ℝ)-1)/1) : EReal) * ((r:EReal)-D) = 0 := by simp

theorem star_one (G M : Space d) (r : ℝ) : starScore G M r 1 = 0 := by
  unfold starScore
  exact order_one_any r _

theorem star_supported (s : matPosRpow G 0 * M = M) (r α : ℝ) :
    starScore G M r α = ↑((α-1)/α * (r-finiteStar M G α)) := by
  simp only [starScore,ite_eq_left s,EReal.coe_mul,EReal.coe_sub]

theorem star_outside (s : matPosRpow G 0 * M ≠ M) (r : ℝ) {α : ℝ} (p : 1 < α) :
    starScore G M r α = ⊥ := by
  unfold starScore
  rw [ite_eq_right s,EReal.sub_top,EReal.mul_bot_of_pos]
  exact EReal.coe_pos.mpr (div_pos (sub_pos.mpr p) (by linarith))

def x169One (M B C : Space d) (r : ℝ) : EReal :=
  ⨆ t ∈ Icc (0:ℝ) 1, ⨆ α ∈ Ici (1:ℝ), starScore (weightedMean C B t) M r α

def x169 (M X B C : Space d) (r : ℝ) : EReal :=
  max (x169One M B C r) (x169One X B C r)

theorem one_upper (M B C : Space d) (r : ℝ) (z : EReal) :
    x169One M B C r ≤ z ↔ ∀ a ∈ pairScores {M} B C r, (a : EReal) ≤ z := by
  simp only [x169One,iSup_le_iff]
  constructor
  · rintro h a ⟨U,hu,t,ht,e⟩
    obtain rfl := mem_singleton_iff.mp hu
    rcases e with rfl|⟨s,α,p,rfl⟩
    · simpa only [star_one,EReal.coe_zero] using h t ht 1 (by simp)
    rw [← star_supported s]
    exact h t ht α p.le
  intro k t ht α ha
  rcases (show 1 ≤ α from ha).eq_or_lt with rfl|p
  · rw [star_one,← EReal.coe_zero]
    exact k 0 ⟨_,mem_singleton M,t,ht,Or.inl rfl⟩
  by_cases s : matPosRpow (weightedMean C B t) 0 * M = M
  · rw [star_supported s]
    exact k _ ⟨_,mem_singleton M,t,ht,Or.inr ⟨s,α,p,rfl⟩⟩
  rw [star_outside s r p]
  exact bot_le

theorem x169_upper (M X B C : Space d) (r : ℝ) (z : EReal) :
    x169 M X B C r ≤ z ↔ ∀ a ∈ pairScores {M,X} B C r, (a : EReal) ≤ z := by
  rw [x169,max_le_iff,one_upper,one_upper]
  constructor
  · rintro ⟨l,u⟩ a ⟨Y,hy,w⟩
    rcases hy with rfl|e
    · exact l _ ⟨_,mem_singleton _,w⟩
    exact u _ ⟨_,e,w⟩
  intro k
  constructor
  · rintro a ⟨Y,hy,w⟩
    exact k _ ⟨Y,Or.inl (mem_singleton_iff.mp hy),w⟩
  rintro a ⟨Y,hy,w⟩
  exact k _ ⟨Y,Or.inr hy,w⟩

theorem coe_from_upper {D : Set ℝ} {b : ℝ} {v : EReal} (ne : D.Nonempty)
    (lub : IsLUB D b) (hv : ∀ z, v ≤ z ↔ ∀ a ∈ D, (a:EReal) ≤ z) :
    v = (b : EReal) := by
  apply le_antisymm ((hv _).mpr (fun _ h => EReal.coe_le_coe (lub.1 h)))
  have k := (hv v).mp le_rfl
  clear hv
  induction v with
  | bot =>
    obtain ⟨a,h⟩ := ne
    exact ((EReal.bot_lt_coe a).not_ge (k a h)).elim
  | coe y => exact EReal.coe_le_coe (lub.2 fun a h => EReal.coe_le_coe_iff.mp (k a h))
  | top => exact le_top

theorem pair_lub (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C}) (r : ℝ) :
    IsLUB (pairScores S B C r) (sSup (familyValues openValues S {B,C} r)) := by
  rw [pair_scores_eq hs ht,family_value_eq hs ht cs ((finite_singleton C).insert B).isCompact]
  exact mean_scores hs cs ht r

theorem x169_exact (hs : StateFamily {M,X}) (ht : StateFamily {B,C}) (r : ℝ) :
    x169 M X B C r = ↑(sSup (familyValues openValues {M,X} {B,C} r)) :=
  coe_from_upper (D := pairScores {M,X} B C r) ⟨0,M,by simp,0,by simp,Or.inl rfl⟩
    (pair_lub hs ((finite_singleton X).insert M).isCompact ht r) (x169_upper M X B C r)

theorem x169_one_exact (hs : StateFamily {M}) (ht : StateFamily {B,C}) (r : ℝ) :
    x169One M B C r = ↑(sSup (familyValues openValues {M} {B,C} r)) :=
  coe_from_upper (D := pairScores {M} B C r) ⟨0,M,by simp,0,by simp,Or.inl rfl⟩
    (pair_lub hs isCompact_singleton ht r) (one_upper M B C r)

end QuantumSpectral

#print axioms QuantumSpectral.starScore
#print axioms QuantumSpectral.order_one_any
#print axioms QuantumSpectral.star_one
#print axioms QuantumSpectral.star_supported
#print axioms QuantumSpectral.star_outside
#print axioms QuantumSpectral.x169One
#print axioms QuantumSpectral.x169
#print axioms QuantumSpectral.one_upper
#print axioms QuantumSpectral.x169_upper
#print axioms QuantumSpectral.coe_from_upper
#print axioms QuantumSpectral.pair_lub
#print axioms QuantumSpectral.x169_exact
#print axioms QuantumSpectral.x169_one_exact
