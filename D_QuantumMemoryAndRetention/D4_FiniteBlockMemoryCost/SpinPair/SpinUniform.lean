import SpinSeparation
import SpinDistance

noncomputable section
namespace SpinLattice
open QuantumCommon SpinGrouped Real Set Filter
set_option maxHeartbeats 1200000

def Inner {n : ℕ} {p L : ℝ} (e : Cut n p L) (z x ρ : ℝ) :=
  ∀ (k : Block n) (i : Level (n:=n) k),
    i ∈ Set.range (e.point k) ↔ |blockFraction (n:=n) k-z| < ρ ∧
      |levelFraction k i-x| < ρ ∧ retained p L (place k i)

variable {p q c s u v ℓ a b r ρ : ℝ}

/-- The constants are fixed before the degree, target size and enumerations
of the central labels are selected. -/
theorem uniform
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (unit : c^2+s^2 = 1)
    (h : arcTie p q c s u v ℓ a b r) (hρ : 0 < ρ) :
    ∃ A > (0:ℝ), ∃ β₀ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      0 < m → m ≤ n → n ≤ 2*m → ∀ β : ℝ, β ≤ β₀ →
      ∀ (e : Cut n p (bandLevel p q s a b r ℓ)) (f : Cut n q (bandLevel p q s a b r ℓ)),
        Inner e r (u^2) ρ → Inner f r ((s*v-c*u)^2) ρ →
        e.Outside f c s A β m ∧ ∀ (k : Block n), 0 < e.count k → 0 < f.count k →
          contactFloor a b r*n ≤ ((n-2*k.val:ℕ):ℝ) := by
  have ht := h
  obtain ⟨_,_,_,_,_,_,ha,hb,_,hr,_⟩ := ht
  have hr' := sub_pos.mpr hr
  obtain ⟨χ,hχ,sep⟩ := retained_separation hp hp' hq hq' hc hs unit h hρ
  obtain ⟨A,hA,β₀,hβ₀,band⟩ := eventually_band hc hs unit hχ (contact_floor_pos ha hb hr)
  refine ⟨A,hA,β₀,hβ₀,?_⟩
  filter_upwards [sep,band,
    contact_loss_limit.eventually_lt_const (by positivity : 0 < (1/2-r)^2/8)] with n gap out small
  intro m hm hmn twice β hβ e f he hf
  have hn := hm.trans_le hmn
  have size (k : Block n) (i j : Level (n:=n) k)
      (hi : retained p (bandLevel p q s a b r ℓ) (place k i))
      (hj : retained q (bandLevel p q s a b r ℓ) (place k j)) :
      contactFloor a b r*n ≤ ((n-2*k.val:ℕ):ℝ) :=
    (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp
      (retained_contact hp hp' hq hq' unit h hn k i j hi hj small.le).2.1
  constructor
  · intro k i j hi hj away
    have d : ρ ≤ |blockFraction (n:=n) k-r| ∨ ρ ≤ |levelFraction k i-u^2| ∨
        ρ ≤ |levelFraction k j-(s*v-c*u)^2| := by
      by_contra! near
      rcases away with left | right
      · exact left ((he k i).mpr ⟨near.1,near.2.1,hi⟩)
      · exact right ((hf k j).mpr ⟨near.1,near.2.2,hj⟩)
    obtain ⟨sx,sy⟩ := gap k i j hi hj d
    exact out m k.val i.val j.val β hmn twice (by omega) hβ (size k i j hi hj) sx sy
  · intro k ek fk
    exact size k _ _ (e.valid k ⟨0,ek⟩) (f.valid k ⟨0,fk⟩)

end SpinLattice

#print axioms SpinLattice.Inner
#print axioms SpinLattice.uniform
