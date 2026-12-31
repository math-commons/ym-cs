import JetCarryChart
import JetMeanScales
/-!
# The outgoing connected field of the compact two-mark integral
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
variable {k : ℤ} (s : PairStep k)

def conditional (f : Field (Cells.fine s.l s.M) → ℂ) (V : Field s.M) :=
  markedPush s.window.cut (heat s.τ s.ε) s.laws f V /
    s.window.cut.applyK (heat s.τ s.ε) s.laws.a V

lemma conditional_regular {f : Field (Cells.fine s.l s.M) → ℂ}
    (m : Bounded f) (g : GaugeFixed f) :
    Measurable (s.conditional f) ∧ GaugeFixed (s.conditional f) := by
  have a := s.window.closed (gauge_admitted m g s.cut.read.regular) s.hε
  have c := s.window.closed s.cut.read.regular.a s.hε
  refine ⟨a.meas.div c.meas,fun t V => ?_⟩
  unfold conditional markedPush
  rw [a.inv t V,c.inv t V]

def covariance := pairAverage s.window.cut (heat s.τ s.ε) s.laws s.φ
def home := parent s.l s.M (s.q 0)
def birthCost := s.weight * (4 * exp (-s.separation) * (correctionPrice s.p / s.output))
def born := Carry.clipped (2*s.birthCost) (Carry.center s.covariance)

lemma birth_pos : 0 < s.birthCost := by
  have := s.wp'
  have := Inherited.output_pos s
  have := s.p.room.scale
  unfold birthCost correctionPrice
  positivity

lemma covariance_regular :
    Measurable s.covariance ∧ GaugeFixed s.covariance := by
  have a := s.conditional_regular (s.valid 0).1 (s.valid 0).2
  have b := s.conditional_regular (s.valid 1).1 (s.valid 1).2
  have d : GaugeFixed (sampleWord s.φ univ) :=
    fun g X => prod_congr rfl (fun i _ => (s.valid i).2 g X)
  have c := s.conditional_regular (bounded_all (fun i => (s.valid i).1) univ) d
  refine ⟨c.1.sub (a.1.mul b.1),fun g V => ?_⟩
  exact congrArg₂ (· - ·) (c.2 g V) (congrArg₂ (· * ·) (a.2 g V) (b.2 g V))

lemma covariance_rated : Rated s.p s.home s.covariance s.birthCost := by
  obtain ⟨X,b,r⟩ := pair_analytic s.hl s.cut ⟨s.src,s.same,s.move⟩ s.pos s.sq s.valid s.wp s.chart
  refine ⟨0,s.weight • X,?_,fun u h t => ?_⟩
  · rw [SpatialCost.scaleCost,abs_of_pos s.wp']
    exact mul_le_mul_of_nonneg_left b s.wp'.le
  change Evaluation.test _ _ = s.covariance (expPoint s.p.t u) - 0
  rw [map_smul,sub_zero]
  change s.weight • evaluate _ X = _
  rw [r u h t,Complex.real_smul,weight,Complex.ofReal_mul,mul_div_cancel₀ _
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (s.wp 0).ne') (Complex.ofReal_ne_zero.mpr (s.wp 1).ne'))]
  rfl

lemma born_regular :
    PricedField (2*s.birthCost) s.born ∧ GaugeFixed s.born := by
  obtain ⟨m,g⟩ := s.covariance_regular
  exact Carry.clip_regular (m.sub measurable_const)
    (fun a V => congrArg (· - s.covariance 1) (g a V)) (by have := s.birth_pos; positivity)

lemma born_exact {V : Field s.M}
    (e : Reenters s.p.t s.p.c V) : s.born V + s.value = s.covariance V := by
  rw [born,Carry.center_flat s.covariance_rated (s.covariance_regular).2 e,
    Carry.center,value,Continuation.exp_zero]
  exact sub_add_cancel _ _

lemma born_zero : s.born 1 = 0 := by
  simp [born,Carry.clipped,Carry.center,truncateAt]

lemma born_chart {w : ℝ} (h : exp 8 * s.birthCost ≤ w) :
    ChartFields s.p (fun _ : Fin 1 => s.home) (fun _ => s.born) (fun _ => w) :=
  Carry.chart_one (Carry.centered_clip s.covariance_rated)
    ((mul_pos (exp_pos _) s.birth_pos).trans_le h) h

#print axioms covariance_rated
#print axioms born_regular
#print axioms born_exact
#print axioms born_zero
#print axioms born_chart
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
