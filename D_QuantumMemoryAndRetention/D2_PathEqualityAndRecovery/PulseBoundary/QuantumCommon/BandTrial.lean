import QuantumCommon.BandUse

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n m r l : ℕ} {p q c s z w H D : ℝ} {t : Fin l → ℝ} {ε : Bool → ℝ}

def bandPlan (n m : ℕ) (p q c s : ℝ) (t : Fin l → ℝ) (w D : ℝ) (ε : Bool → ℝ) : Prop :=
  ∃ (b : ℕ) (_ : 0 < b) (u : Fin b ↪ Fin (n/2+1)) (z H y d K a : ℝ)
    (J : Fin l → ℝ) (R : ℕ),
    (∀ i, z-H ≤ t i ∧ t i ≤ z) ∧ 1 ≤ d ∧ spinSlope p ≤ K ∧ spinSlope q ≤ K ∧
    0 ≤ a ∧ a+R ≤ w ∧ (∀ i, 0 < J i) ∧
    energyFits (fun i => n-2*(u i).val) (fun i => spinEnergy p n (u i).val)
      (spinSlope p) d (z-H) z ∧
    energyFits (fun i => n-2*(u i).val) (fun i => spinEnergy q n (u i).val)
      (spinSlope q) d y y ∧
    (∀ i k x y', energyZone (fun i => n-2*(u i).val)
      (fun i => spinEnergy p n (u i).val) (spinSlope p) d K (t k) i x →
      energyZone (fun i => n-2*(u i).val)
      (fun i => spinEnergy q n (u i).val) (spinSlope q) d K y i y' →
      4*D*J k ≤ d * spinEntry c s (n-2*(u i).val) x y') ∧
    ∀ k, bandTest n m b p q c s (t k) y a (J k) D R ε

set_option maxHeartbeats 2500000 in
theorem band_trial (L : SpinPieces n m (spinCap n m))
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hu : c^2+s^2=1) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D)
    (hf : ∀ b, ∑ t, ∑ j, (L b t j)ᴴ * L b t j = 1)
    (he : ∀ i, spinNear (waveChannel (spinSpread L) (blockDiagonal' (spinPairRows p q c s n i)))
      (blockDiagonal' (spinPairRows p q c s m i)) (ε i))
    (h : bandPlan n m p q c s t w D ε) : spinTrial L t w D := by
  obtain ⟨b,hb,u,z,H,y,d,K,a,J,R,ht,hd,hK,hK',ha,hw,hJ,hf₀,hf₁,hxy,hcheck⟩ := h
  obtain ⟨e,f,hx,hy,hr⟩ := spin_input (F := spinSpace m) (J := SpinIndex n m (spinCap n m))
    u hp hp' hq hq' hu t J ht hd hK hK' hD hJ hf₀ hf₁ hxy
  have hpos : 0 < ⌊d⌋₊ := Nat.floor_pos.mpr hd
  refine ⟨b,hb,hr _ w (fun _ => 1) (fun _ => spinTurn c s m)
    (fun _ => targetEnergy p m) (fun _ => targetEnergy q m)
    a R (fun _ => by simp) (fun _ => spin_turn_unit m hu) ha hw ?_ ?_⟩
  · intro k i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcent,_⟩ := hcheck k
    exact band_central L
      (fun j => wavePacket (energyCols (spinSeat n (u j)) (e j k)))
      (fun j => wavePacket (energyCols (spinFrame c s (spinSeat n (u j))) (f j)))
      hu (hJ k).le hcent i
  · intro k
    obtain ⟨N,H',A,E,G,κ,α,δ,hR,hα,hH,hA,hE,hκ,hδ,hcard,hbig,hrow,hrow',_,hl,hh,hfin⟩ :=
      hcheck k
    rw [← Fintype.card_fin b] at hcard hfin
    have hx' := band_first L hf u (fun i => e i k) hp hp' hn hm hpos
      (fun i j => (hx i k j).2) (he false) hbig hcard hrow
    have hy' := band_second L hf u f hq hq' hu hn hm hpos
      (fun i j => (hy i j).2) (he true) hbig hcard hrow'
    exact band_use (p := p) (q := q) (t := t k) (w := y) (a := a) (R := R) (N := N)
      (H := H') (A := A) (G := G) (κ := κ) (δ := δ) (α := α) (E := E) (D := J k * (D * Fintype.card (Fin b))) L
      (fun j => wavePacket (energyCols (spinSeat n (u j)) (e j k)))
      (fun j => wavePacket (energyCols (spinFrame c s (spinSeat n (u j))) (f j)))
      hu hx' hy' hR hα hH hA hE hκ hδ hl hh hfin

end QuantumCommon
