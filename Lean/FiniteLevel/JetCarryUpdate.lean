import JetCarryArc
/-!
# A single signed integration followed by an arbitrary stationary interval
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

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

def fee (w : ℝ) := w * (correctionPrice s.p / s.output)

lemma fee_pos {w : ℝ} (hw : 0 < w) : 0 < s.fee w := by
  have := Inherited.output_pos s
  have := s.p.room.scale
  unfold fee correctionPrice
  positivity

lemma rest_at_one (v : s.Inherited) : v.rest = v.field 0 1 := by
  rw [Inherited.rest,Continuation.exp_zero,center_one]

variable {n : ℕ} {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ}
  {q : Fin n → Site (Cells.fine s.l s.M)} {w : Fin n → ℝ}

lemma fee_paid (good : regularMarks φ) (hw : ∀ i, 0 < w i)
    (chart : ChartFields s.p q φ w) :
    FullCost s.p (parent s.l s.M ∘ q)
      (fun i V => s.conditional (φ i) V - φ i (s.E.center V)) (s.fee ∘ w) := by
  intro i
  obtain ⟨X,b,r⟩ := analytic_update s.hl s.cut ⟨s.src,s.same,s.move⟩ s.pos s.sq good hw chart i
  refine ⟨w i • X,?_,fun u a t => ?_⟩
  · rw [SpatialCost.scaleCost,abs_of_pos (hw i)]
    exact mul_le_mul_of_nonneg_left b (hw i).le
  change Evaluation.test _ _ = _
  rw [map_smul]
  change w i • evaluate _ X = _
  rw [r u a t,Complex.real_smul,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hw i).ne')]
  rfl

lemma drift (good : regularMarks φ) (hw : ∀ i, 0 < w i)
    (chart : ChartFields s.p q φ w) (j : Fin n) :
    ‖s.conditional (φ j) 1 - φ j 1‖ ≤ s.fee (w j) := by
  have h := (s.fee_paid good hw chart).point j (u₁:=0) (by simpa using s.p.room.live.le)
  simpa only [Continuation.exp_zero,center_one,Function.comp_apply] using h

variable {a B b : ℝ} {A : Locations 2} {i : Fin 2}
  {C : Field s.M → Field (Cells.fine s.l s.M)}

theorem run_mean (four : Fourth s.p B a) (edge : ClassicalEdge s.p s.B s.E C)
    (good : regularMarks φ) (hw : ∀ i, 0 < w i)
    (chart : ChartFields s.p q φ w) (j : Fin n)
    (site : q j = address _ A i)
    (old : Runs s.p a s.A s.β A i (φ j) b) :
    Runs s.p a s.B.output s.output A i (s.conditional (φ j))
      (b/(s.l.val:ℝ)^4 + B*s.fee (w j)) := by
  have r := (s.conditional_regular (good j).1 (good j).2).2
  have orbit := diff_orbits s.move edge.center (good j).2 r
  have z : Rated s.p (address s.M A i)
      (fun U => s.conditional (φ j) U - φ j (C U)) (s.fee (w j)) := by
    obtain ⟨X,t,v⟩ := s.fee_paid good hw chart j
    simp only [Function.comp_apply,site,address_parent] at t
    refine ⟨0,X,t,fun u h k => ?_⟩
    simp only [v u h k,sub_zero,edge.center.read (good j).2 h]
  refine ((old.advance edge).sum (Carry.inject four (s.fee_pos (hw j)).le orbit z)).agree 0 ?_
  intro U _
  simp only [Function.comp_apply]
  ring

#print axioms fee_paid
#print axioms drift
#print axioms run_mean
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
