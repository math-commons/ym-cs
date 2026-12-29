import LoopTimeChargeProbe
/-!
# The whole row of spectator windings fits inside the same wall
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable {x : Base N} (f : Probe x m)

lemma Probe.on_wall {r : ℕ} (q : (N 1).val = endIndex r + 1)
    (β t : ℝ) (a : Line N) :
    OnWall (Charge.central x q) (f.central e β t a) := by
  intro B U V
  have u (z : Base N) (h : z.2 = x.2) :=
    wall_tracks e x q B U V (y:=z) h
  have w (z : Base N) (h : z.2 = x.2) :=
    spoke_eq e β t a (i:=(z,0)) (u x rfl) (u z h) (u (δ 0 z) h)
      (wall_cross e x q B U V h)
  have b := f.depends _ _ (fun y h => loop_eq e a (u y h))
  rw [Probe.central,Probe.central,b,w x rfl,w (previous x 0) rfl]

lemma Probe.bounded (d : EvenBox N) (p : 0 ≤ β) (k : ℤ) (t : ℝ) (a : Line N) :
    ‖∫ U, density β k U * (f.fn (loop e (U,a)) * bundle e x β t (U,a)) ∂prior N‖ ≤
      ‖Z N β k‖ := by
  obtain ⟨r,q⟩ := d 1
  have w := no_self d
  have v := two_planes (Charge.central x q) d β k (i:=0) (by change (0:Axis) ≠ 1;decide)
    (vertical e x w p t a x rfl) (vertical e x w p t a (previous x 1) rfl)
    (f.centre_cont e β t a) (near e x q w p t a) (far e x q w p t a)
    (f.on_wall e q β t a) (f.centre_bound e w p t a)
  simpa only [Probe.central,vertical,bundle,mul_assoc] using v

end Charge

#print axioms Charge.Probe.on_wall
#print axioms Charge.Probe.bounded

end YMCS.Torus.WilsonLoop.Time
