import JetShadeTrace
/-!
# Coordinates for following a retained field through the stationary lifts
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
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {f g : Frame r X z}

namespace Frame
def Point (f : Frame r X z) := {u : AngleSlot f.grid → ℝ // ‖u‖ ≤ p.c}

def origin (f : Frame r X z) : f.Point :=
  ⟨0,by simpa using p.room.live.le⟩

def atPoint (f : Frame r X z) (x : f.Point) := expPoint p.t x.val

def move (e : f = g) (x : f.Point) : g.Point := e ▸ x

def bond (f : Frame r X z) (x : f.Point) := f.state.ψ (f.atPoint x)

def mark (f : Frame r X z) (x : f.Point) (i : Fin 2) := f.state.φ i (f.atPoint x)

lemma move_bond (e : f = g) (x : f.Point) : g.bond (move e x) = f.bond x := by
  subst g
  rfl

lemma move_mark (e : f = g) (x : f.Point) (i : Fin 2) :
    g.mark (move e x) i = f.mark x i := by
  subst g
  rfl

end Frame
namespace Passage
variable (v : Passage r X z ρ)

lemma back_exists (x : v.last.Point) :
    ∃ y : v.first.Point, v.first.atPoint y = v.w.lift (v.last.atPoint x) := by
  obtain ⟨u,q,b⟩ := v.w.edge.small (v.last.atPoint x) ⟨x.val,x.property,rfl⟩
  exact ⟨⟨u,q⟩,b⟩

def back (x : v.last.Point) := Classical.choose (v.back_exists x)

theorem back_read (x : v.last.Point) :
    v.first.atPoint (v.back x) = v.w.lift (v.last.atPoint x) :=
  Classical.choose_spec (v.back_exists x)

#print axioms back_read
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
