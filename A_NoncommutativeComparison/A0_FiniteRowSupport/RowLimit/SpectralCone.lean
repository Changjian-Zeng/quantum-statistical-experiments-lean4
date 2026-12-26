import SpectralClasses
import SpectralInverse

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists CatalystCenterPetz
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
variable {T : Type}

def cone (u : Classes T) : AddSubmonoid (Classes T) where
  carrier := {x | ∃ n : ℕ, x ≤ n • u}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [add_smul]; exact add_le_add hn hm⟩

instance coneMono (u : Classes T) : AddLeftMono (cone u) :=
  ⟨fun x y z h => show x.val + y.val ≤ x.val + z.val from add_le_add le_rfl
    (show y.val ≤ z.val from h)⟩

def origin (u : Classes T) : cone u := ⟨u,1,by simp⟩

theorem cone_base (u : Classes T) (x : cone u) : 0 ≤ x := base x.val

theorem dominates (u : Classes T) : Universal (origin u) := by
  intro x
  obtain ⟨n,hn⟩ := x.property
  exact ⟨n,hn⟩

theorem outside_zero {u y : Classes T} (h : y ∉ cone u) : capacity u y = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨_,⟨n,m,_,he,rfl⟩,rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  have e : y ≤ m • y := by simpa using nsmul_le_nsmul_left (base y) (show 1 ≤ m from hm)
  exact (h ⟨n,e.trans he⟩).elim

theorem inside_inverse {u y : Classes T} (h : y ∈ cone u) :
    capacity u y = (envelope (origin u) ⟨y,h⟩)⁻¹ := by
  rw [← capacity_inverse (cone_base u) (dominates u)]
  rfl

def spectralRate (u y : Classes T) : ℝ≥0∞ :=
  if h : y ∈ cone u then (envelope (origin u) ⟨y,h⟩)⁻¹ else 0

theorem reciprocal (u y : Classes T) : capacity u y = spectralRate u y := by
  unfold spectralRate
  split
  · exact inside_inverse ‹_›
  exact outside_zero ‹_›

theorem words_rate (X Y : Table T) :
    sSup (ENNReal.ofReal '' blockSlopes (stochastic X.row Y.row)) =
      capacity (point X) (point Y) := by
  simp only [capacity,slopes,blockSlopes,point_blocks]

theorem ordinary_rate (X Y : Table T) :
    asymptoticRateOf (stochastic X.row Y.row) = spectralRate (point X) (point Y) := by
  have h := plain_stable (fun i => diagLaw (X.row i))
    (fun i => diagLaw (Y.row i))
    (fun i => (diagonal_state _ (X.nonneg i) (X.norm i)).2)
    (fun i => (diagonal_state _ (Y.nonneg i) (Y.norm i)).2)
  rw [stochastic_eq] at h
  rw [rate_eq_blocks h,words_rate,reciprocal]

end ListSpectrum

#print axioms ListSpectrum.cone
#print axioms ListSpectrum.origin
#print axioms ListSpectrum.cone_base
#print axioms ListSpectrum.dominates
#print axioms ListSpectrum.outside_zero
#print axioms ListSpectrum.inside_inverse
#print axioms ListSpectrum.spectralRate
#print axioms ListSpectrum.reciprocal
#print axioms ListSpectrum.words_rate
#print axioms ListSpectrum.ordinary_rate
#print axioms ListSpectrum.coneMono
