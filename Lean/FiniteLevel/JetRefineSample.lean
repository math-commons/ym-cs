import JetRefineDifference
/-!
# Reading propagated prefixes on a gauge orbit of the incoming chart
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
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

variable (i : Fin (h.n+1))

abbrev Domain := Field (t.edge i).first.grid

def reads (U : t.Domain i) (y : t.Trail i.val) :=
  Equivalent U ((t.edge i).first.atPoint (Frame.move (t.before i).symm (y.pt i)))

def Inside (U : t.Domain i) := ∃ y, t.reads i U y

lemma inside (U : t.Domain i) (x : (t.edge i).first.Point)
    (b : Equivalent U ((t.edge i).first.atPoint x)) : t.Inside i U := by
  obtain ⟨y,q⟩ := t.trails i i.isLt.le (Frame.move (t.before i) x)
  refine ⟨y,?_⟩
  have cancel {f g : Frame r X z} (e : f = g) (a : f.Point) :
      Frame.move e.symm (Frame.move e a) = a := by subst g; rfl
  rwa [reads,q,cancel]

def approximate (f : t.Trail i.val → ℂ) (U : t.Domain i) :=
  if b : t.Inside i U then f b.choose else 0

lemma read_test (U : t.Domain i) (y : t.Trail i.val) (b : t.reads i U y)
    (f : t.Domain i → ℂ) (hf : GaugeFixed f) :
    f U = f ((t.edge i).first.atPoint (Frame.move (t.before i).symm (y.pt i))) := by
  obtain ⟨g,e⟩ := b
  rw [e,hf]

lemma sample_mark (U : t.Domain i) (y : t.Trail i.val) (b : t.reads i U y) (j : Fin 2) :
    (t.tests i).ref.δ j U = y.mark j i - ((y.mark j 0).re:ℂ) := by
  rw [← y.deterministic i.isLt.le]
  refine (t.read_test i U y b _ ((t.tests i).ref.small j).valid.2).trans ?_
  exact congrArg₂ (· - ·) (Frame.move_mark (t.before i).symm (y.pt i) j)
    (Reference.move_both (t.before i).symm _ (y.pt i) j)

def diff (U : t.Domain i) := (t.edge i).d.ψ U - (t.tests i).prior U

lemma sample_bond (U : t.Domain i) (y : t.Trail i.val) (b : t.reads i U y) :
    t.diff i U = y.bond i - y.reference i i.isLt.le := by
  have cancel {f g : Frame r X z} (e : f = g) (w : RealBond f) (a : f.Point) :
      (RealBond.move e w).value (Frame.move e a) = w.value a := by subst g; rfl
  refine (t.read_test i U y b _ (t.tests i).inherited.valid.2).trans ?_
  exact congrArg₂ (· - ·) (Frame.move_bond (t.before i).symm (y.pt i))
    (cancel (t.before i).symm _ (y.pt i))

#print axioms sample_mark
#print axioms sample_bond
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
