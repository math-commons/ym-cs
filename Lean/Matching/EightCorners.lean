import FoldPeriod
import ScaleInvariant
/-!
# Exact partition of the Brillouin cube into eight folded boxes
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

abbrev Corner := Fin 3 → Bool
def chart (b : Corner) (q : Triple) : Triple := fun i => fold (b i) (q i)
lemma chart_meas (b : Corner) : Measurable (chart b) :=
  measurable_pi_lambda _ (fun i => (fold_meas (b i)).comp (measurable_pi_apply _))

def central : Set Triple := Set.Icc (fun _ => -(π/2)) (fun _ => π/2)
def base := (MeasureTheory.volume : Measure Triple).restrict central

lemma product_arc (a b : ℝ) : (MeasureTheory.volume : Measure Triple).restrict
    (Set.Icc (fun _ => a) (fun _ => b)) = Measure.pi (fun _ : Fin 3 => arc a b) := by
  rw [volume_pi,← Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc,Measure.restrict_pi_pi]
  rfl

instance : IsFiniteMeasure half := by unfold half arc; infer_instance
instance : IsFiniteMeasure full := by unfold full arc; infer_instance

lemma corners : measureBox = ∑ b : Corner, base.map (chart b) := by
  rw [measureBox,box,product_arc]
  change Measure.pi (fun _ : Fin 3 => full) = _
  apply Measure.pi_eq
  intro s _
  rw [Measure.finsetSum_apply]
  have e (b : Corner) : (base.map (chart b)) (Set.univ.pi s) =
      ∏ i, (half.map (fold (b i))) (s i) := by
    rw [base,central,product_arc]
    change ((Measure.pi (fun _ : Fin 3 => half)).map (fun x i => fold (b i) (x i))) _ = _
    rw [Measure.pi_map_pi (f:=fun i => fold (b i)) (fun i => (fold_meas _).aemeasurable),
      Measure.pi_pi]
  simp_rw [e,split_period,Measure.finsetSum_apply]
  exact (Fintype.prod_sum (κ:=fun _ : Fin 3 => Bool) fun i b => (half.map (fold b)) (s i)).symm

lemma total_corners (ht : 0 < t) :
    total t = ∑ b : Corner, ∫ q, density t (chart b q) ∂base := by
  have h : Integrable (density t) measureBox := (density_cont ht).integrableOn_Icc
  rw [corners,integrable_finsetSum_measure] at h
  rw [total,corners,integral_finsetSum_measure h]
  exact sum_congr rfl fun b _ =>
    integral_map (chart_meas b).aemeasurable (density_cont ht).aestronglyMeasurable

#print axioms total_corners

end YMCS.Terminal.Band.Scale
end
