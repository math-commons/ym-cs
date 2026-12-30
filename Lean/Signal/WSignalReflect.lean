import WSignalEnergyWindow
import WilsonArrayTurn
/-!
# The opposite Fourier character exactly reverses its signed energy measure
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
variable {M : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) (p : ℕ) (m : Index)
    {t c γ : ℝ}

include A in
lemma wave_turn (d : t ∈ Set.Ioo (0:ℝ) 1) :
    curve R p m (1-t) = curve R p (-m) t := by
  have h := (A.tests p).prices.samples t
  have e := h.turn (A.tests p).prices.grows
  have u : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [d.2],by linarith [d.1]⟩
  exact tendsto_nhds_unique ((mode_converges A p m u e).congr
    (fun _ => Momentum.turn m)) (mode_converges A p (-m) d h)

include A in
lemma flip (μ : FiniteMeasure ℝ) (u : Laplace μ (transform R p m)) :
    Laplace (μ.map (fun x => -x)) (transform R p (-m)) := by
  refine u.turn.congr (fun s h => ?_)
  simp only [transform,show (1:ℝ)/2 + -s = 1-(1/2+s) by ring,wave_turn A p m
    (t:=1/2+s) ⟨by linarith [h.1], by linarith [h.2]⟩]

lemma reflected (μ : FiniteMeasure ℝ) (r w : ℝ) :
    ((μ.map (fun x => -x)):Measure ℝ).real (Set.Ioo r w) = mass μ r w := by
  have s : (fun x : ℝ => -x) ⁻¹' Set.Ioo r w = Set.Ioo (-w) (-r) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioo]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [mass,Measure.real,FiniteMeasure.toMeasure_map,Measure.map_apply measurable_neg
    measurableSet_Ioo,s]
  rfl

#print axioms wave_turn
#print axioms flip
#print axioms reflected
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
