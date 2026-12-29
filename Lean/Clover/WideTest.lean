import WideMiddle
/-!
# A five-shape criterion with adjustable aspect and precision
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


structure Test (F : Logs) (r m c : ℕ) (p C ε : ℝ) : Prop where
  positive : 0 < m
  middle : c+c = 3*m+1
  floor : 1/2 ≤ C
  count : C ≤ (r:ℝ)+1/8
  nn : 0 ≤ ε
  precision : price m (spanAt r) ^ 2 * (7*ε) ≤ FiveBox.tiny
  corners : Ends F (3*m) p (C+ε)
  center : C ≤ value F p (c,c,c)

def Pass (F : Logs) (r : ℕ) :=
  ∃ m c p C ε, Test F r m c p C ε

def Often (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, Pass (B.logs l j) r

theorem Pass.enough (w : Pass (B.logs l j) r) : B.Propagates l j r := by
  obtain ⟨_,_,_,_,_,h⟩ := w
  exact propagate (to_grid (around h.corners h.middle h.nn h.center)
    h.positive h.floor h.count h.precision)

theorem Often.scalar (w : Often B l r) (o : 0 < r) : ThermalBound.Scalar l r :=
  Schedule.scalar_of_grid o (w.mono fun _ v => v.enough)

theorem Often.plane (w : Often B l r) (o : 0 < r) : Constructed l :=
  construct (w.scalar o)

#print axioms Pass.enough
#print axioms Often.scalar
#print axioms Often.plane

end YMCS.Marked.FiniteLevel.WindowTest
