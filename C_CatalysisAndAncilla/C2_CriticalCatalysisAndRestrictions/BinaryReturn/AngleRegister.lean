import AngleSlots

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

variable {I O H J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
  {x y : J → H → ℂ} {a b : J → ℝ}
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def marked (a : J → ℝ) (u : J → Bool → ℂ) := rayState a (fun j => slot j (u j))

structure Register (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  a : J → ℝ
  b : J → ℝ
  u : J → Bool → ℂ
  v : J → Bool → ℂ
  ha : ∀ j, 0 ≤ a j
  hb : ∀ j, 0 ≤ b j
  unitL : ∀ j, 0 < a j → rayInner (u j) (u j) = 1
  unitR : ∀ j, 0 < b j → rayInner (v j) (v j) = 1
  joint : ∃ j, 0 < a j ∧ 0 < b j
  nz : ∀ j, 0 < a j → 0 < b j → rayInner (u j) (v j) ≠ 0
  channel : CommonChannel (X ⊗ₖ marked a u) (Y ⊗ₖ marked b v)
    (marked a u ⊗ₖ U) (marked b v ⊗ₖ V)

attribute [instance] Register.finite Register.dec

theorem register_of_pair (h : PureFlags a b x y)
    (nz : ∀ j, 0 < a j → 0 < b j → rayInner (x j) (y j) ≠ 0)
    (c : CommonChannel (X ⊗ₖ rayState a x) (Y ⊗ₖ rayState b y)
      (rayState a x ⊗ₖ U) (rayState b y ⊗ₖ V)) :
    Nonempty (Register X Y U V) := by
  let w := pair (occupied a x) (occupied b y)
  let z := fun j t => slot j (factor (w j) t)
  let u := fun j => factor (w j) false
  let v := fun j => factor (w j) true
  obtain ⟨j,hj,kj,r⟩ := h.common
  refine ⟨⟨J,a,b,u,v,h.nonnegL,h.nonnegR,?_,?_,⟨j,hj,kj⟩,?_,?_⟩⟩
  · intro l e
    rw [show u l = factor (w l) false from rfl,factor_gram]
    simp [w,pair,occupied,e,h.left l l e e]
  · intro l e
    rw [show v l = factor (w l) true from rfl,factor_gram]
    simp [w,pair,occupied,e,h.right l l e e]
  · intro l e f
    rw [show u l = factor (w l) false from rfl,show v l = factor (w l) true from rfl,factor_gram]
    simpa [w,pair,occupied,e,f] using nz l e f
  have nh : Nonempty H := by
    by_contra h
    let _ : IsEmpty H := ⟨fun i => h ⟨i⟩⟩
    simp [rayInner] at r
  obtain ⟨o⟩ := nh
  have e : (frame w)ᴴ * frame w = (frame z)ᴴ * frame z := frame_gram h
  have left : frame w * side a false * (frame w)ᴴ = rayState a x :=
    (frame_side w a false).trans (occupied_state a x h.nonnegL)
  have right : frame w * side b true * (frame w)ᴴ = rayState b y :=
    (frame_side w b true).trans (occupied_state b y h.nonnegR)
  have p : frame z * side a false * (frame z)ᴴ = marked a u := frame_side z a false
  have q : frame z * side b true * (frame z)ᴴ = marked b v := frame_side z b true
  have f := gram_channel _ _ e (j,false) (side a false) (side b true)
  have g := gram_channel _ _ e.symm o (side a false) (side b true)
  rw [left,right,p,q] at f g
  have iden : CommonChannel X Y X Y := channel_reindex (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  exact channel_comp (parallel_channels iden g) (channel_comp c (channel_keep f U V))

theorem of_pure (p : HasPureReturn X Y U V) : Nonempty (Register X Y U V) := by
  obtain ⟨J,H,fj,dj,fh,dh,a,b,x,y,h,c⟩ := p
  obtain ⟨k,l⟩ := split_flags h
  exact register_of_pair k l (by rw [split_state,split_state]; exact c)

end FlagAngles
