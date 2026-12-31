import ParityBareLadder
/-!
# The first pair on the signed microscopic density
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Ward.Path YMCS.SpatialCost YMCS.RowSubstitution
variable {N : Shape} {β a r t b d : ℝ}

open Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible YMCS.MarkedIntegral
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {l : ℕ+} {τ : ℝ} {k : ℤ} (p : Setup l τ k)

variable {M : Shape} {γ K A C ρ F : ℝ}

namespace FirstCut
variable {p} (c : FirstCut p γ K M β)
    (hl : 2 ≤ l.val) (ha : 0 < a) (hb : 0 < β) (hd : 0 < d)
    (m : ℕ+) (e : Fin 2 → Label) (q : Fin 2 → Site (fine l M))

def step (c : FirstCut p γ K M β)
    (hl : 2 ≤ l.val) (ha : 0 < a) (hb : 0 < β) (hd : 0 < d)
    (m : ℕ+) (e : Fin 2 → Label) (q : Fin 2 → Site (fine l M)) : PairStep k where
  l := l
  M := M
  β := β
  τ := τ
  ε := c.ε
  γ := γ
  ξ := K
  p := p
  laws := Laws.start (fine l M) β k
  window := c.U
  A := c.Y
  P := c.P
  B := c.B
  E := c.E
  hε := c.hs
  φ i := field a β k m d (e i) (q i)
  w _ := size p a β d
  q := q
  hl := hl
  cut := c.cut
  src := c.src
  same := c.same
  move := c.move
  pos := c.he
  sq := c.sq
  valid i := valid m (e i) (q i)
  wp _ := size_pos p ha hb hd
  chart := chart p m e q ha hb hd

lemma price (i : Fin 2) :
    (c.step hl ha hb hd m e q).w i =
      initialConstant p * (c.step hl ha hb hd m e q).output * (d/(a*l.val))^3 :=
  scale_identity p _ _ _

lemma separation :
    (c.step hl ha hb hd m e q).separation =
      (rateOut p.s₂ - p.s₂.r) * ((1/l.val:ℝ) * Ward.Path.length (q 1) (q 0)) := by
  change _ * (|(1/(l.val:ℝ))| * _) = _
  rw [abs_of_pos (by positivity)]
  rfl

end FirstCut

def emptyCarry (s : PairStep k) (w : ℝ) (hw : 0 < w) : s.Inherited where
  field _ _ := 0
  w _ := w
  q _ := s.q 0
  valid _ := ⟨⟨measurable_const,0,le_rfl,fun _ => (norm_zero).le⟩,fun _ _ => rfl⟩
  wp _ := hw
  chart := inherited_zero s.p _ w

open PairStep.Inherited in
lemma same_sample (s : PairStep k) (w : ℝ) (hw : 0 < w) :
    (emptyCarry s w hw).centered = (fun U => ∏ i, s.φ i U) := by
  funext U
  change 0 + (∏ i, s.φ i U) - 0 = _
  simp

#print axioms FirstCut.price
#print axioms FirstCut.separation
#print axioms same_sample
end YMCS.Torus.ParityClover.Bare
end
