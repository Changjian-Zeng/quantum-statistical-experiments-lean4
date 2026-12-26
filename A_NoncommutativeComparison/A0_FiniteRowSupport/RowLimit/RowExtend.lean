import RowExchange

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

def Piece (x y p q : M) : Prop := p = q ∨ ∃ d, Span x y p q d

theorem piece_mix (h : Piece x y p q) (a b : M) : Piece x y (a*p+b) (a*q+b) := by
  rcases h with rfl|⟨d,k⟩
  · exact .inl rfl
  exact .inr ⟨_,(k.scale a).offset b⟩

theorem piece_mul (h : Piece x y p q) (k : Piece x y r s) : Piece x y (p*r) (q*s) := by
  rcases h with rfl|⟨d,u⟩ <;> rcases k with rfl|⟨e,v⟩
  · exact .inl rfl
  · exact .inr ⟨_,v.scale p⟩
  · rw [mul_comm p,mul_comm q]
    exact .inr ⟨_,u.scale r⟩
  exact .inr ⟨_,u.product v⟩

structure Law (R : M → M → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  offset : ∀ {a b}, R a b → ∀ c, R (a+c) (b+c)
  scale : ∀ {a b} (c : M), R (a*c) (b*c) ↔ R a b

variable {R : M → M → Prop} {a b c : M}

theorem sum_order (l : Law R) (h : R a b) (k : R p q) : R (a+p) (b+q) := by
  refine l.trans (l.offset h p) ?_
  rw [add_comm b,add_comm b]
  exact l.offset k b

def extend (R : M → M → Prop) (x y a b : M) :=
  ∃ p q, Piece x y p q ∧ R (a*q) (b*p)

theorem extend_base (h : R a b) : extend R x y a b :=
  ⟨1,1,.inl rfl,by simpa only [mul_one]⟩

theorem extend_pair (l : Law R) : extend R x y x y :=
  ⟨x,y,.inr ⟨1,.var⟩,by rw [mul_comm]; exact l.refl _⟩

theorem extend_trans (l : Law R) (h : extend R x y a b) (k : extend R x y b c) :
    extend R x y a c := by
  obtain ⟨p,q,u,h⟩ := h
  obtain ⟨r,s,v,k⟩ := k
  refine ⟨_,_,piece_mul u v,?_⟩
  have h' := (l.scale s).mpr h
  have k' := (l.scale p).mpr k
  rw [mul_right_comm b] at h'
  rw [mul_right_comm c] at k'
  rw [← mul_assoc,← mul_assoc]
  exact l.trans h' k'

theorem extend_offset (l : Law R) (h : extend R x y a b) (c : M) :
    extend R x y (a+c) (b+c) := by
  obtain ⟨p,q,u,h⟩ := h
  refine ⟨_,_,piece_mix u b (c*q),?_⟩
  have k := (l.scale (b+c)).mpr (l.offset h (c*q))
  rw [← add_mul,mul_right_comm,mul_comm (b*p+c*q)] at k
  rwa [← add_mul b,← mul_assoc]

theorem extend_scale (l : Law R) (c : M) : extend R x y (a*c) (b*c) ↔ extend R x y a b := by
  unfold extend
  simp only [mul_right_comm a c,mul_right_comm b c,l.scale c]

theorem extend_law (l : Law R) : Law (extend R x y) :=
  ⟨fun a => extend_base (l.refl a),extend_trans l,extend_offset l,extend_scale l⟩

theorem intersect (l : Law R) (h : extend R x y a b) (k : extend R y x a b) : R a b := by
  obtain ⟨p,q,hp,h⟩ := h
  obtain ⟨s,r,hr,k⟩ := k
  rcases hp with rfl|⟨d,u⟩
  · exact (l.scale _).mp h
  rcases hr with rfl|⟨e,v⟩
  · exact (l.scale _).mp k
  obtain ⟨e',v'⟩ := reverse v
  have w := sum_order l ((l.scale e').mpr h) ((l.scale d).mpr k)
  simp only [mul_assoc,← mul_add] at w
  rw [exchange u v'] at w
  exact (l.scale _).mp w

end RowCompare

#print axioms RowCompare.Piece
#print axioms RowCompare.piece_mix
#print axioms RowCompare.piece_mul
#print axioms RowCompare.Law
#print axioms RowCompare.sum_order
#print axioms RowCompare.extend
#print axioms RowCompare.extend_base
#print axioms RowCompare.extend_pair
#print axioms RowCompare.extend_trans
#print axioms RowCompare.extend_offset
#print axioms RowCompare.extend_scale
#print axioms RowCompare.extend_law
#print axioms RowCompare.intersect
