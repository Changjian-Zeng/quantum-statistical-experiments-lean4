import QuantumSpectral.RegScores

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Filter Topology
variable {X Y : Space d} {S T : Set (Space d)}

variable {G C : Space d} {r a : ℝ}

def finiteStar (M G : Space d) (α : ℝ) : ℝ :=
  Real.log (matPosRpow
    (matPosRpow G ((1-α)/(2*α)) * M * matPosRpow G ((1-α)/(2*α))) α).trace.re / (α-1)

def finiteScores (G M : Space d) (r : ℝ) : Set ℝ :=
  {a | a = 0 ∨ matPosRpow G 0 * M = M ∧
    ∃ α : ℝ, 1 < α ∧ a = (α-1)/α*(r-finiteStar M G α)}

theorem order_score (pg : G.PosSemidef) (pm : M ∈ flatStates d)
    (sup : matPosRpow G 0 * M = M) (r : ℝ) {α : ℝ} (p : 1 < α) :
    interiorScore G M r ((α-1)/α) = (α-1)/α * (r-finiteStar M G α) := by
  have pa : 0 < α := by linarith
  have pb : 0 < α-1 := sub_pos.mpr p
  have e : 1/(1-((α-1)/α)) = α := by
    rw [show 1-(α-1)/α = 1/α by field_simp; ring,one_div_one_div]
  unfold interiorScore finiteStar
  rw [e,moment_psd_norm (tilt_psd pg pm.1 _) pa, Real.log_rpow (tilt_moment_pos pg pm sup _ pa)]
  unfold tilt
  rw [show -((α-1)/α)/2 = (1-α)/(2*α) by field_simp; ring]
  field_simp

theorem finite_open (pg : G.PosSemidef) (pm : M ∈ flatStates d) (r : ℝ) :
    finiteScores G M r = openValues G M r := by
  ext a
  refine or_congr Iff.rfl (and_congr_right fun sup => ?_)
  constructor
  · rintro ⟨α,p,rfl⟩
    have pa : 0 < α := by linarith
    exact ⟨(α-1)/α,⟨div_pos (sub_pos.mpr p) pa,(div_lt_one pa).mpr (by linarith)⟩,
      (order_score pg pm sup r p).symm⟩
  rintro ⟨t,ht,rfl⟩
  have pt := sub_pos.mpr ht.2
  have p : 1 < 1/(1-t) := (one_lt_div pt).mpr (by linarith [ht.1])
  refine ⟨_,p,?_⟩
  rw [← order_score pg pm sup r p]
  congr 1
  field_simp
  ring

def pairScores (S : Set (Space d)) (B C : Space d) (r : ℝ) : Set ℝ :=
  {a | ∃ M ∈ S, ∃ t ∈ Icc (0:ℝ) 1, a ∈ finiteScores (weightedMean C B t) M r}

theorem pair_scores_eq (hs : StateFamily S) (ht : StateFamily {B,C}) (r : ℝ) :
    pairScores S B C r = scoresOn S (meanSet B C) r := by
  have u := (ht.2 B (by simp)).1
  have v := (ht.2 C (by simp)).1
  ext a
  constructor
  · rintro ⟨M,hm,t,ht',h⟩
    rw [finite_open (weighted_pos v u ht') (hs.2 M hm),weighted_swap v u ht'] at h
    exact ⟨_,⟨1-t,⟨by linarith [ht'.2],by linarith [ht'.1]⟩,rfl⟩,M,hm,h⟩
  rintro ⟨_,⟨t,ht',rfl⟩,M,hm,h⟩
  rw [← finite_open (weighted_pos u v ht') (hs.2 M hm),weighted_swap u v ht'] at h
  exact ⟨M,hm,1-t,⟨by linarith [ht'.2],by linarith [ht'.1]⟩,h⟩

theorem pair_value (hs : StateFamily S) (cs : IsCompact S) (ht : StateFamily {B,C}) (r : ℝ) :
    sSup (pairScores S B C r) = sSup (familyValues openValues S {B,C} r) := by
  rw [pair_scores_eq hs ht,mean_exact hs cs ht]

end QuantumSpectral

#print axioms QuantumSpectral.finiteStar
#print axioms QuantumSpectral.finiteScores
#print axioms QuantumSpectral.order_score
#print axioms QuantumSpectral.finite_open
#print axioms QuantumSpectral.pairScores
#print axioms QuantumSpectral.pair_scores_eq
#print axioms QuantumSpectral.pair_value
