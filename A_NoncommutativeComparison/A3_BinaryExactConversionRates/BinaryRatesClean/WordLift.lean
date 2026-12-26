import WordPower

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L : Type}

theorem word_lift {X Y : Packet L} {T : Matrix X.D Y.D ℂ} (t : Links X Y T)
    (β : Type) [Fintype β] [DecidableEq β] :
    Links (words X β) (words Y β) (wpow β T) := by
  intro i
  change wpow β T * wpow β (Y.val i) = wpow β (X.val i) * wpow β T
  rw [← wpow_mul, ← wpow_mul, t i]

theorem word_iso {D E : Type} [Fintype D] [DecidableEq E] {T : Matrix D E ℂ}
    (h : Tᴴ * T = 1) (β : Type) [Fintype β] [DecidableEq β] :
    (wpow β T)ᴴ * wpow β T = 1 := by
  rw [wpow_star, ← wpow_mul, h, wpow_one]

theorem word_slot (X Y : Packet L) (T : Matrix X.D Y.D ℂ)
    {β : Type} [Fintype β] [DecidableEq β] (σ : Equiv.Perm β) :
    (show Sq (β → X.D) from slotRep X β σ) * wpow β T =
      wpow β T * (show Sq (β → Y.D) from slotRep Y β σ) := by
  let p := slotPerm X σ
  let q := slotPerm Y σ
  have he : permute p * wpow β T * (permute q)ᴴ = wpow β T := by
    rw [permute_sandwich]
    ext x y : 1
    exact Equiv.prod_comp σ (fun b => T (x b) (y b))
  change permute p * wpow β T = wpow β T * permute q
  calc
    _ = permute p * wpow β T * (permute q)ᴴ * permute q := by
      rw [Matrix.mul_assoc _ (permute q)ᴴ, permute_iso, Matrix.mul_one]
    _ = _ := by rw [he]

end ExteriorPowers

#print axioms ExteriorPowers.word_lift
#print axioms ExteriorPowers.word_iso
#print axioms ExteriorPowers.word_slot
