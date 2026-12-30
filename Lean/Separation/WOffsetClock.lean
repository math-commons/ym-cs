import WOffsetDates
/-! Two different squares in the time reflection. No spatial restrictions enter. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Tile
def tick (β : ℝ) (k a : ℕ) (v : Plane.Base N) (x : ℤ) :=
  fieldAt β k a (Plane.join v (x:Stamp N))

lemma tick_cont (a : ℕ) (v : Plane.Base N) (x : ℤ) : Continuous (tick β k a v x) :=
  (Contour.continuous _).div_const _

lemma tick_slab (e : XJ.Cut N r) {R x : ℤ} (v : Plane.Base N)
    (z : 0 ≤ R) (u : R ≤ x) (w : x ≤ r-R-1) :
    Slab R (r-R-1) (tick β k a v x) := by
  intro U V p
  have q := fun y i => p (y,i)
  have j : (0:Axis) ≠ 2 := by decide
  have l : (1:Axis) ≠ 2 := by decide
  have h : Plane.join v (x:Stamp N) 2 = (x:Stamp N) := rfl
  rw [tick,fieldAt,fieldAt,Contour.value,Contour.value,Tile.rect,Tile.rect,
    transverse_run q _ h e j z u w,transverse_run q _ h e l z u w,
    transverse_run q _ ((other j _ a).trans h) e l z u w,
    transverse_run q _ ((other l _ a).trans h) e j z u w]

lemma tick_shift (a : ℕ) (v : Plane.Base N) (x t : ℤ) (U : Field N) :
    moveField t (tick β k a v x) U = tick β k a v (x+t) U := by
  have m : Plane.join v (x:Stamp N) + Plane.join 0 (t:Stamp N) =
      Plane.join v ((x+t:ℤ):Stamp N) := by
    funext i; fin_cases i
    · exact add_zero v.1
    · exact add_zero v.2
    · exact (Int.cast_add x t).symm
  unfold moveField tick fieldAt shiftBy
  rw [traced_shift,m]

lemma tick_mirror (e : (N 2).val = endIndex n + 1)
    (d : EvenBox N) (f : 1 ≤ β) (a : ℕ) (v : Plane.Base N) (x : ℤ) (U : Field N) :
    conj (tick β k a v x ((origin e).mirror U)) = tick β k a v (-x) U := by
  have r : conj (unitMean N β k a) = unitMean N β k a := mean_real _ d f
  have c (C : Contour N) : conj (C.value ((origin e).mirror U)) =
      C.value ((origin e).mirror U) := C.real _
  have m : (origin e).image (Plane.join v (x:Stamp N)) = Plane.join v ((-x:ℤ):Stamp N) := by
    funext i
    by_cases w : i = 2
    · subst i
      rw [reflected_height,Int.cast_neg];rfl
    rw [transverse e _ w]
    fin_cases i <;> first | rfl | contradiction
  have j : (0:Axis) ≠ (origin e).axis := by change (0:Axis) ≠ 2;decide
  have l : (1:Axis) ≠ (origin e).axis := by change (1:Axis) ≠ 2;decide
  unfold tick fieldAt
  rw [map_div₀,c,r,Contour.value,Contour.value,Tile.rect,Tile.rect,
    mirror_run _ j,mirror_run _ j,mirror_run _ l,mirror_run _ l,mirror_end _ j,mirror_end _ l,m]

theorem tick_read (d : EvenBox N) (f : 1 ≤ β) (v w : Plane.Base N) (x y t : ℤ) :
    XJ.innerRP β k (moveField (t-1) (tick β k a v x)) (tick β k b w y) =
      StripFrame.read β k a b (v-w) (x+y+t) := by
  obtain ⟨_,e⟩ := d 2
  rw [at_site e (tick_cont _ _ _) (tick_cont _ _ _) t]
  simp_rw [tick_mirror e d f,tick_shift]
  apply sites_pair (Plane.join v ((x+t:ℤ):Stamp N)) (Plane.join w ((-y:ℤ):Stamp N))
  change ((x+t:ℤ):Stamp N) - ((-y:ℤ):Stamp N) = _
  push_cast;abel

#print axioms tick_read
#print axioms tick_slab

end YMCS.Torus.WilsonLoop.Time.Separation
