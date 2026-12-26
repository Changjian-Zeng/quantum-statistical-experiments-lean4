import RowCancellation
import SpectralMaximum

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

structure Direction (M : Type*) [Products M] where
  R : M → M → Prop
  U : M
  laws : Law R
  complete : ∀ x y, R x y ∨ R y x
  unit : R 1 U
  strict : ¬ R U 1

structure Sector (D : Direction M) where
  val : M
  pos : D.R 1 val
  bound : ∃ n : ℕ, D.R val (D.U^n)

variable {D : Direction M}

theorem sector_eq {a b : Sector D} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

def neutral (D : Direction M) : Sector D :=
  ⟨1,D.laws.refl _,1,by simpa using D.unit⟩

def sample (D : Direction M) : Sector D :=
  ⟨D.U,D.unit,1,by rw [pow_one]; exact D.laws.refl _⟩

def combine (a b : Sector D) : Sector D :=
  ⟨a.val*b.val,by simpa only [one_mul] using order_product D.laws a.pos b.pos,
    by
      obtain ⟨n,hn⟩ := a.bound
      obtain ⟨m,hm⟩ := b.bound
      exact ⟨n+m,by rw [pow_add]; exact order_product D.laws hn hm⟩⟩

def repeatSector (n : ℕ) (a : Sector D) : Sector D :=
  ⟨a.val^n,by simpa only [one_pow] using order_power D.laws a.pos n,
    by
      obtain ⟨m,hm⟩ := a.bound
      exact ⟨m*n,by rw [pow_mul]; exact order_power D.laws hm n⟩⟩

instance sectorMonoid : AddCommMonoid (Sector D) where
  zero := neutral D
  add := combine
  nsmul := repeatSector
  add_assoc := fun _ _ _ => sector_eq (mul_assoc _ _ _)
  add_comm := fun _ _ => sector_eq (mul_comm _ _)
  zero_add := fun _ => sector_eq (one_mul _)
  add_zero := fun _ => sector_eq (mul_one _)
  nsmul_zero := fun _ => sector_eq (pow_zero _)
  nsmul_succ := fun _ _ => sector_eq (pow_succ _ _)

instance sectorOrder : Preorder (Sector D) where
  le x y := D.R x.val y.val
  le_refl := fun _ => D.laws.refl _
  le_trans := fun _ _ _ => D.laws.trans

instance sectorMono : AddLeftMono (Sector D) :=
  ⟨fun a b c h => order_product D.laws (D.laws.refl a.val) (show D.R b.val c.val from h)⟩

theorem sector_zero (a : Sector D) : 0 ≤ a := a.pos

theorem universal (D : Direction M) : ListSpectrum.Universal (sample D) := fun a => a.bound

theorem sector_height (D : Direction M) : 0 < ListSpectrum.height (sample D) (sample D) := by
  refine lt_of_lt_of_le zero_lt_one (le_csInf
    (ListSpectrum.scale_nonempty (universal D) _) ?_)
  rintro _ ⟨n,m,hn,e,rfl⟩
  change D.R (D.U^n) (D.U^m) at e
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast order_strict D.laws D.unit D.strict e

theorem sector_test (D : Direction M) : Nonempty (ListSpectrum.Tests (sample D)) := by
  obtain ⟨g,_⟩ := ListSpectrum.attain sector_zero (universal D) (sector_height D)
  exact ⟨g⟩

end RowCompare

#print axioms RowCompare.Direction
#print axioms RowCompare.Sector
#print axioms RowCompare.sector_eq
#print axioms RowCompare.neutral
#print axioms RowCompare.sample
#print axioms RowCompare.combine
#print axioms RowCompare.repeatSector
#print axioms RowCompare.sectorMonoid
#print axioms RowCompare.sectorOrder
#print axioms RowCompare.sectorMono
#print axioms RowCompare.sector_zero
#print axioms RowCompare.universal
#print axioms RowCompare.sector_height
#print axioms RowCompare.sector_test
