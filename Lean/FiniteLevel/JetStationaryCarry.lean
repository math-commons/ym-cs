import JetStationaryBond
/-!
# The real reference for the entire connected field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable (x : Reference d.frame) (y : RealBond d.frame)

def refBond (U : Field w.M) := extendPatch p (w.added d x y) U - w.added d x y 1

lemma bond_read {U : Field w.M} (q : InPatch p U) :
    w.refBond d x y U = w.added d x y U - w.added d x y 1 := by
  rw [refBond,extend_on (w.added_orbits d x y) q]

lemma ref_real (U : Field w.M) : (w.refBond d x y U).im = 0 := by
  rw [refBond,Complex.sub_im,w.added_real,sub_zero,extendPatch]
  split
  · exact w.added_real d x y _
  rfl

def nextBond (v : w.Follows d e) : RealBond e.frame where
  ψ := w.refBond d x y
  valid := valid_subtract (extend_valid
    ((w.added_size d x y).here (r.threshold_floor.trans w.floor)) (w.added_orbits d x y))
    ⟨bounded_scalar _ (w.added d x y 1),fun _ _ => rfl⟩
  real := w.ref_real d x y
  zero := by
    have q : InPatch p (1 : Field w.M) :=
      ⟨0,by simpa using p.room.live.le,Continuation.exp_zero _⟩
    exact (w.bond_read d x y q).trans (sub_self _)
  size := (w.added_size d x y).agree (w.added d x y 1) (fun _ q => w.bond_read d x y q)
  error := by
    refine (w.added_error d x y).agree (w.connected d 1 - w.added d x y 1) ?_
    intro U q
    change e.ψ U - w.refBond d x y U = _
    rw [v.centered U (in_patch q),w.bond_read d x y q]
    ring!

#print axioms bond_read
#print axioms nextBond
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
