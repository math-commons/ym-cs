import CloverShellCount
/-! The normalization price for incident plaquettes grows at most linearly in the number of marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
variable {P : ℝ}

lemma weighted_hits (β : ℝ) (k : ℤ) (x : Fin n → Site N) (s : ℝ) :
    (fun U => ‖density β k U‖ * hits x s U) = fun U =>
      ∑ b : Incidence n, (events x s b).indicator (fun V => ‖density β k V‖) U := by
  funext U
  rw [hits,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : U ∈ events x s b <;> simp [h]

lemma hits_int (β : ℝ) (k : ℤ) (x : Fin n → Site N) (s : ℝ) :
    Integrable (fun U => ‖density β k U‖ * hits x s U) (prior N) := by
  rw [weighted_hits]
  exact integrable_finsetSum _ fun b _ =>
    (density_integrable β k).norm.indicator (measurable_excess _ _)

lemma hits_bound (h : FaceControl N β k P) (x : Fin n → Site N) (s : ℝ) :
    variationOf β k (hits x s) ≤ 12 * n * Real.exp (P - β*s/128) := by
  rw [variationOf, weighted_hits β k x s,integral_finsetSum _ (fun b _ =>
    (density_integrable β k).norm.indicator (show MeasurableSet (events x s b) from measurable_excess _ _)),Finset.sum_div]
  refine (sum_le_sum (g:=fun _ => Real.exp (P-β*s/128)) fun b _ => ?_).trans_eq ?_
  · rw [integral_indicator (show MeasurableSet (events x s b) from measurable_excess _ _)]
    exact h _ s
  simp [Incidence,Corners,Axis]
  ring

end YMCS.Marked.Shell
end
