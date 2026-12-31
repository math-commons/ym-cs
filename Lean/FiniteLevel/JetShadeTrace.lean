import JetShadeScalar
/-!
# Retaining the actual marked fields along a signed history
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
open Cluster PairStep

/-- Store the two marks and the connected field with their grid,
coupling and action. Adjacent edges must agree on this entire object. -/
structure Frame (r : Rule p) (X : Locations 2) (z : ℝ) where
  grid : Shape
  action : Field grid → ℝ
  scale : ℝ
  state : State r X z action scale

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}

def State.frame (d : State r X z Y β) : Frame r X z := ⟨_,_,_,d⟩

structure Passage (r : Rule p) (X : Locations 2) (z ρ : ℝ) where
  w : Layer r X z ρ
  d : State r X z w.Y w.β
  e : State r X z w.D.output w.F
  exactStep : w.Follows d e
  odd : OddState d

namespace Passage
variable (v : Passage r X z ρ)
def first := v.d.frame
def last := v.e.frame
def realizes {s : PairStep k} (a : Inherited s) :=
  (⟨s,a⟩ : Σ s : PairStep k, Inherited s) = ⟨v.w.step v.d,v.w.old v.d⟩

/-- Apply a one-layer result to the actual pair and inherited insertion
of a history without identifying separately chosen conditional laws. -/
theorem apply {s : PairStep k} {a : Inherited s} (h : v.realizes a)
    (T : (s : PairStep k) → Inherited s → Prop)
    (u : T (v.w.step v.d) (v.w.old v.d)) : T s a := by
  exact Eq.mpr (congrArg (fun q : Σ s : PairStep k, Inherited s => T q.1 q.2) h) u

lemma ratio : (l.val:ℝ) * v.last.scale = v.first.scale :=
  mul_div_cancel₀ _ (by positivity)

lemma output {s : PairStep k} {a : Inherited s} (h : v.realizes a) :
    s.output = v.last.scale := v.apply h (fun t _ => t.output = v.last.scale) rfl

end Passage

abbrev Law := Σ M : Shape, Laws M

def Frame.wilsonAction (f : Frame r X z) : Prop :=
  f.action = fun U => f.scale * Torus.energy U

def Frame.bareLaw (f : Frame r X z) : Law := ⟨_,Laws.start f.grid f.scale k⟩

def Passage.inLaw (v : Passage r X z ρ) : Law := ⟨_,v.w.J⟩

def Passage.outLaw (v : Passage r X z ρ) : Law :=
  ⟨_,v.w.J.out v.w.U.cut v.w.hs⟩

variable {P : Controls} {s : Sample}
/-- The origin predicate specifies the microscopic fields themselves.
The edges record equality of the successive states, in addition to the
sample and normalization identities already present in the history. -/
structure Linked (r : Rule p) (X : Locations 2) (ρ : ℝ) (initial : Frame r X z → Prop)
    (h : History k P z s) where
  frame : ℕ → Frame r X z
  start : initial (frame 0)
  edge : Fin (h.n+1) → Passage r X z ρ
  before : ∀ i, (edge i).first = frame i
  after : ∀ i, (edge i).last = frame (i.val+1)
  same : ∀ i, (edge i).realizes (h.A i)
  /-- The law on the restricted charts, distinct from the unrestricted
  law used to account for discarded configurations in the sample. -/
  restricted : ℕ → Law
  bare : restricted 0 = (frame 0).bareLaw
  incoming : ∀ i, (edge i).inLaw = restricted i
  outgoing : ∀ i, (edge i).outLaw = restricted (i.val+1)
  initialAction : (frame 0).wilsonAction

#print axioms Passage.apply
#print axioms Passage.output
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
