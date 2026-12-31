import JetRelayTangent
import TwinOrbit
import QuotientSeries
/-!
# Extending a stationary observable from the entire retained chart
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
/-- Use all gauge translates of the chart. Choosing a representative
is harmless only after checking agreement on the overlaps. -/
def extendPatch (p : Setup l τ k) (f : Field M → ℂ) (U : Field M) :=
  if h : ∃ u : AngleBox M p.c, Presents p U u then
    f (expPoint p.t h.choose.val) else 0

lemma rotated (x y : Frames M) (U : Field M) :
    Torus.rotate x (Torus.rotate y U) = Torus.rotate (x*y) U := by
  funext i
  simp [Torus.rotate,mul_assoc]

lemma view_rotate {u : AngleBox M p.c} {U : Field M} (x : Frames M) :
    Presents p (Torus.rotate x U) u ↔ Presents p U u := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y*x,h.trans (rotated y x U)⟩
  rintro ⟨y,h⟩
  exact ⟨y*x⁻¹,by rw [rotated,inv_mul_cancel_right,h]⟩

lemma extend_value (o : OnOrbits p f) {u : AngleBox M p.c} {U : Field M}
    (e : Presents p U u) : extendPatch p f U = f (expPoint p.t u.val) := by
  let a : ∃ v : AngleBox M p.c, Presents p U v := ⟨u,e⟩
  rw [extendPatch,dif_pos a]
  refine o _ _ ⟨u.val,u.property,rfl⟩ ⟨a.choose.val,a.choose.property,rfl⟩ ?_
  obtain ⟨x,h⟩ := e
  rw [h]
  exact (view_rotate x).mpr a.choose_spec

lemma extend_fixed (o : OnOrbits p f) : GaugeFixed (extendPatch p f) := by
  intro x U
  by_cases h : ∃ u, Presents p U u
  · obtain ⟨u,e⟩ := h
    exact (extend_value o ((view_rotate x).mpr e)).trans (extend_value o e).symm
  have n : ¬ ∃ u, Presents p (Torus.rotate x U) u := fun ⟨u,e⟩ => h ⟨u,(view_rotate x).mp e⟩
  rw [extendPatch,dif_neg n,extendPatch,dif_neg h]

lemma extend_on (o : OnOrbits p f) {U : Field M} (e : InPatch p U) : extendPatch p f U = f U := by
  obtain ⟨u,q,rfl⟩ := e
  refine extend_value o (u:=⟨u,q⟩) ⟨1,?_⟩
  funext i
  simp [Torus.rotate]

#print axioms extend_value
#print axioms extend_fixed
#print axioms extend_on
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
