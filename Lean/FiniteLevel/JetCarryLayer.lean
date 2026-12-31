import JetCarryState
import ParityCommonSource
/-!
# Marked data on a recorded edge of the signed ladder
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
structure Layer (r : Rule p) (X : Locations 2) (z ρ : ℝ) where
  M : Shape
  β : ℝ
  ε : ℝ
  γ : ℝ
  ξ : ℝ
  Y : Field (Cells.fine l M) → ℝ
  P : Field (Cells.fine l M) → ℝ
  D : Branch l M β τ Y
  E : Branch l M β τ P
  U : Comparison.Window l M
  I : Laws (Cells.fine l M)
  J : Laws (Cells.fine l M)
  N : Shape
  W : Laws N
  j : ℕ
  G : ℝ
  C : ℝ
  he : 0 < ε
  sq : β * ε^2 = (l.val:ℝ)
  hs : 0 ≤ heat τ ε
  cut : LayerCut p.t p.c p.b ε p.ε (rateOut p.s₂) γ ξ D E J U hs
  src : RecordedSource p D E ε J U
  common : ExactSourceWith (Common D p.t (scaleHigh p.s₂) k 0) p.s₂ E p.t p.c ε p.ε J.a
  lift : Field M → Field (Cells.fine l M)
  edge : ClassicalEdge p D E lift
  prev : GridReceipt p γ ξ G C ρ j β W I J
  next : GridReceipt p γ ξ G C ρ (j+1) (β/l.val) W
    (I.out (Comparison.Cut.whole l M) hs) (J.out U.cut hs)
  loss : EdgeToll p ρ j β J U.cut hs
  pos : 0 < ρ
  hz : 0 < z
  floor : r.threshold ≤ β/l.val
  inside : ∀ V : Field M, Forest.flat p.r₀ V → Reenters p.t p.c V
  gap : 3*r.c*(z*(β/l.val)) ≤ (rateOut p.s₂ - p.s₂.r) *
    dist (scaledSite l (address (Cells.fine l M) X 1))
      (scaledSite l (address (Cells.fine l M) X 0))

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)

def F := w.β / l.val
def whole := w.I.out (Comparison.Cut.whole l w.M) w.hs
def x := z*w.F

lemma start : r.threshold ≤ w.β := r.previous w.floor
lemma fp : 0 < w.F := w.next.pos
lemma xp : 0 < w.x := mul_pos w.hz w.fp
lemma mono : w.F ≤ w.β := div_le_self w.prev.pos.le (by exact_mod_cast l.pos)

def step : PairStep k where
  l := l
  M := w.M
  β := w.β
  τ := τ
  ε := w.ε
  γ := w.γ
  ξ := w.ξ
  p := p
  laws := w.J
  window := w.U
  A := w.Y
  P := w.P
  B := w.D
  E := w.E
  hε := w.hs
  φ := d.φ
  w _ := weight (r.leaf z w.β)
  q := address _ X
  hl := r.block
  cut := w.cut
  src := w.src.1
  same := w.src.2.1
  move := w.src.2.2
  pos := w.he
  sq := w.sq
  valid := d.regular
  wp _ := weight_pos (r.leaf_pos w.hz w.start)
  chart := d.chart w.hz w.start

def old : (w.step d).Inherited where
  field _ := d.ψ
  w _ := weight (r.bond z w.β)
  q _ := address _ X 0
  valid _ := d.valid
  wp _ := weight_pos (r.bond_pos w.hz w.start)
  chart := d.single w.hz w.start

lemma rest : (w.old d).rest = 0 := ((w.step d).rest_at_one _).trans d.zero

lemma input_eq : (w.old d).centered = d.observable := by
  funext U
  rw [PairStep.Inherited.centered,w.rest,sub_zero]
  change d.ψ U + (∏ i, d.φ i U) = _
  rw [Fin.prod_univ_two]
  rfl

#print axioms step
#print axioms old
#print axioms input_eq
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
