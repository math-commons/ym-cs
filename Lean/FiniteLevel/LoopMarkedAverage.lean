import LoopMarkedSeries

/-!
# Absolute tag series commute with integrals of bounded conditional probes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

open scoped YMCS.AbsoluteSeries
open YMCS.RowSubstitution
variable {U : Type}

def weigh (c : ℂ) (R : Series U) := atom 0 c * R

lemma entry_weigh (m : U →₀ ℕ) (c : ℂ) (R : Series U) :
    entry m (weigh c R) = c * entry m R := by
  have h := (projection m).hasSum ((reconstruct R).mul_left (atom 0 c))
  change HasSum (fun n => entry m (atom 0 c * atom n (entry n R))) (entry m (weigh c R)) at h
  rw [← h.tsum_eq,tsum_eq_single m]
  · simp [atom_mul,readAtom]
  intro n hn
  simp [atom_mul,readAtom,hn]

lemma ev_weigh (v : U → ℂ) (hv : disk v) (c : ℂ) (R : Series U) :
    ev v (weigh c R) = c * ev v R := by
  change Evaluation.test (character v hv) (atom 0 c * R) = _
  rw [mul_atom,basis_eval,(character v hv).zero,one_mul]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℂ}
    {y : Ω → J → ℂ} (R : Series (J ⊕ U))

lemma weigh_integrable [Fintype J] (d : Integrable D μ)
    (g : AEStronglyMeasurable (fun x => seriesAt R (y x)) μ)
    (k : ∀ᵐ x ∂μ, disk (y x)) :
    Integrable (fun x => weigh (D x) (seriesAt R (y x))) μ := by
  obtain ⟨C,h⟩ := series_bounded R
  have m := atom_zero_continuous (U:=U) |>.comp_aestronglyMeasurable d.aestronglyMeasurable
  apply (d.norm.mul_const C).mono' (m.mul g)
  filter_upwards [k] with x hx
  exact (norm_mul_le _ _).trans (by rw [norm_atom]; gcongr; exact h _ hx)

lemma average_entry {F : Ω → Series U} (m : U →₀ ℕ)
    (h : Integrable (fun x => weigh (D x) (F x)) μ) :
    entry m (∫ x, weigh (D x) (F x) ∂μ) = ∫ x, D x * entry m (F x) ∂μ := by
  have y := (projection m).integral_comp_comm h
  change (∫ x, entry m (weigh (D x) (F x)) ∂μ) = entry m _ at y
  simpa only [entry_weigh] using y.symm

lemma average_eq [Fintype U] {T : Series U}
    (h : Integrable (fun x => weigh (D x) (seriesAt R (y x))) μ)
    (k : ∀ᵐ x ∂μ, disk (y x))
    (t : ∀ v : U → ℂ, disk v → ev v T = ∫ x, D x * Complex.exp (ev (Sum.elim (y x) v) R) ∂μ) :
    T = ∫ x, weigh (D x) (seriesAt R (y x)) ∂μ := by
  apply Degrees.germ_ext
  refine Eventually.of_forall fun z hz => ?_
  have r := rc_unit hz
  refine (t (rc z) r).trans ?_
  rw [show MeanSeries.unitPoint z hz = character (rc z) r from rfl]
  change _ = Evaluation.test _ _
  rw [← (Evaluation.test _).integral_comp_comm h]
  apply integral_congr_ae
  filter_upwards [k] with x hx
  change _ = ev (rc z) _
  rw [ev_weigh _ r,series_ev _ hx r]

#print axioms entry_weigh
#print axioms ev_weigh
#print axioms weigh_integrable
#print axioms average_entry
#print axioms average_eq
end YMCS.Torus.WilsonLoop.Marked
