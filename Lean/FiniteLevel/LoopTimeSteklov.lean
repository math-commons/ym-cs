import LoopTimeAverage
/-!
# Steklov averages in the strong generator domain
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E]

lemma shift_primitive (x : E) (h r : ℝ≥0) :
    (reduced A).T h (primitive A x r) = primitive A x ((h:ℝ)+r) - primitive A x h := by
  have c := orbit_regularity A x
  unfold primitive
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (c.intervalIntegrable _ _),
    eq_sub_iff_add_eq,add_comm]
  have e : (∫ t in (0:ℝ)..(r:ℝ), (reduced A).T h (traceOrbit A x t)) =
      ∫ t in (0:ℝ)..(r:ℝ), traceOrbit A x ((h:ℝ)+t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (NNReal.coe_nonneg r)] at ht
    change (reduced A).T h (traceOrbit A x t) = traceOrbit A x ((h:ℝ) + t)
    rw [traceOrbit,traceOrbit,← (reduced A).law,Real.toNNReal_add (NNReal.coe_nonneg h) ht.1,
      Real.toNNReal_coe]
  rw [e,intervalIntegral.integral_comp_add_left,add_zero]
  exact intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _)

lemma exchange_primitive (x : E) (h r : ℝ≥0) :
    primitive A x r - (reduced A).T h (primitive A x r) =
      primitive A x h - (reduced A).T r (primitive A x h) := by
  rw [shift_primitive,shift_primitive,add_comm (h:ℝ)]
  abel

lemma average_shift (x : E) (h r : ℝ≥0) :
    average A r x - (reduced A).T h (average A r x) =
      (r:ℝ)⁻¹ • (primitive A x h - (reduced A).T r (primitive A x h)) := by
  rw [average,ContinuousLinearMap.map_smul_of_tower,← smul_sub,exchange_primitive]

lemma shift_bound (x : E) (h r : ℝ≥0) :
    ‖average A r x - (reduced A).T h (average A r x)‖ ≤
      2 * (h:ℝ) / (r:ℝ) * ‖project A x‖ := by
  rw [average_shift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹)]
  have b := (reduced A).contract r (primitive A x h)
  have c := primitive_bound A x h
  calc
    _ ≤ (r:ℝ)⁻¹ * (‖project A x‖ * (h:ℝ) + ‖project A x‖ * (h:ℝ)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add c (b.trans c))) (by positivity)
    _ = _ := by ring

/-- The positive Hamiltonian graph, with the convention T(t) = exp(-t H). -/
def energyGraph (u v : E) : Prop :=
  Tendsto (fun h : ℝ≥0 => (h:ℝ)⁻¹ • (u - A.T h u)) (𝓝[>] 0) (𝓝 v)

theorem average_energy (x : E) (r : ℝ≥0) :
    energyGraph (reduced A) (average A r x)
      ((r:ℝ)⁻¹ • (project A x - (reduced A).T r (project A x))) := by
  have h := average_limit A x
  have k := h.sub ((((reduced A).T r).continuous.tendsto _).comp h)
  refine (tendsto_const_nhds (x := (r:ℝ)⁻¹) |>.smul k).congr fun t => ?_
  change (r:ℝ)⁻¹ • (average A t x - (reduced A).T r (average A t x)) = _
  rw [average_shift,average_shift,smul_comm,exchange_primitive]


end Transfer

#print axioms Transfer.shift_primitive
#print axioms Transfer.exchange_primitive
#print axioms Transfer.average_shift
#print axioms Transfer.shift_bound
#print axioms Transfer.energyGraph
#print axioms Transfer.average_energy

end YMCS.Torus.WilsonLoop.Time
