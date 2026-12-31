import JetCarryUpdate
/-!
# The connected field passed to the next integration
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

namespace Inherited
variable {s : PairStep k} (v : s.Inherited)

def combined (V : Field s.M) := s.conditional (v.field 0) V + s.covariance V

lemma combined_regular : Measurable v.combined ∧ GaugeFixed v.combined := by
  obtain ⟨m,g⟩ := s.conditional_regular (v.valid 0).1 (v.valid 0).2
  exact ⟨m.add s.covariance_regular.1,fun a V =>
    congrArg₂ (· + ·) (g a V) (s.covariance_regular.2 a V)⟩

lemma combined_zero : v.combined 1 - v.rest = v.change + s.value := by
  unfold combined change mean value
  rw [Continuation.exp_zero,add_sub_right_comm]
  rfl

lemma combined_read {V : Field s.M} (e : Reenters s.p.t s.p.c V) :
    s.conditional v.centered V =
      (v.combined V - v.combined 1 +
        s.conditional (s.φ 0) V * s.conditional (s.φ 1) V) + (v.change + s.value) := by
  have nz := cut_live s.cut e
  have b : Bounded (sampleWord s.φ univ) := bounded_all (fun i => (s.valid i).1) univ
  rw [← v.combined_zero]
  unfold combined covariance pairAverage conditional averageMark
  rw [shift_read]
  unfold mixed
  rw [marked_add s (v.valid 0).1 b,sub_div,mul_div_cancel_right₀ _ nz,add_div]
  ring

variable {a B b : ℝ} {A : Locations 2} {C : Field s.M → Field (Cells.fine s.l s.M)}

theorem run_combined (four : Fourth s.p B a) (edge : ClassicalEdge s.p s.B s.E C)
    (q : s.q 0 = address _ A 0) (q' : v.q 0 = s.q 0)
    (old : Runs s.p a s.A s.β A 0 (v.field 0) b) :
    Runs s.p a s.B.output s.output A 0 v.combined
      (b/(s.l.val:ℝ)^4 + B*s.fee (v.w 0) + B*s.birthCost) := by
  have bill := s.covariance_rated
  rw [home,q,address_parent] at bill
  exact (s.run_mean four edge v.valid v.wp v.chart 0 (q'.trans q) old).sum
    (Carry.inject four s.birth_pos.le (s.covariance_regular.2.orbits _) bill)

lemma combined_bound
    (h : v.field 0 1 = 0) : ‖v.change + s.value‖ ≤ s.fee (v.w 0) + s.birthCost := by
  have r := s.drift v.valid v.wp v.chart 0
  rw [h,sub_zero] at r
  obtain ⟨X,b₁,r₁⟩ := pair_analytic s.hl s.cut ⟨s.src,s.same,s.move⟩ s.pos s.sq s.valid s.wp s.chart
  rw [← v.combined_zero,rest_at_one,h,sub_zero,combined]
  refine (norm_add_le _ _).trans (add_le_add r ?_)
  have k : ∀ i, |(0 : AngleSlot s.M → ℝ) i| ≤ 1 := by simp
  have x := (congrArg norm (r₁ 0 (by simpa using s.p.room.live.le) k).symm).trans_le
    ((Evaluation.contract _ _).trans ((SpatialCost.boundNorm _ _).trans b₁))
  rw [Continuation.exp_zero,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (s.wp 0).le,Real.norm_of_nonneg (s.wp 1).le] at x
  exact (div_le_iff₀ s.wp').mp x |>.trans_eq (mul_comm _ _)

#print axioms run_combined
#print axioms combined_read
#print axioms combined_bound
end Inherited
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
