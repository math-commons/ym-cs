import JetLagPrice
/-!
# Transporting a past insertion without adding any fresh terms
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
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2} {d e : Frame r X z} {n : ℕ}


structure Stored (d : Frame r X z) (i : Fin 2) (B : ℝ) where
  field : Field d.grid → ℂ
  valid : Bounded field ∧ GaugeFixed field
  size : Runs p r.a d.action d.scale X i field B

namespace Stored
def move (q : d = e) (f : Stored d i B) : Stored e i B := q ▸ f

def value (f : Stored d i B) (x : d.Point) := f.field (d.atPoint x)

lemma move_value (q : d = e) (f : Stored d i B) (x : e.Point) :
    (move q f).value x = f.value (Frame.move q.symm x) := by
  subst e
  rfl

variable (v : Passage r X z ρ) (f : Stored v.first i B)

lemma orbits : OnOrbits p (f.field ∘ v.w.lift) :=
  center_orbits (v.w.step v.d).move v.w.edge.center f.valid.2

def push (c : ℝ) (u : B / (l.val:ℝ)^4 ≤ c) : Stored v.last i c where
  field := extendPatch p (f.field ∘ v.w.lift)
  valid := extend_valid ((f.size.advance v.w.edge).here (r.threshold_floor.trans v.w.floor))
    (orbits v f)
  size := by
    refine ((f.size.advance v.w.edge).weaken u).agree 0 ?_
    intro U a
    rw [sub_zero]
    exact extend_on (orbits v f) a

lemma push_value (u : B / (l.val:ℝ)^4 ≤ c) (x : v.last.Point) :
    (push v f c u).value x = f.value (v.back x) := by
  refine (extend_on (orbits v f) (U:=v.last.atPoint x) ⟨x.val,x.property,rfl⟩).trans ?_
  exact congrArg f.field (v.back_read x).symm

#print axioms push_value
end Stored
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
