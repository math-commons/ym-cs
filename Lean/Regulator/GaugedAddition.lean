import PairedValue
import ReadAllocation

namespace YMCS.OutputRow
open Finset Occurrence Masked RootSplit CountableRows Vertices MeasureTheory PatchLaw
noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (V : Input ι α E ℂ) (P : Parameters)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure]

open AbsoluteSeries AbsoluteComposition Evaluation Ward

open Filter Torus AnalyticHistory Ward.Link
open scoped Topology
variable {J K : Type*} [DecidableEq K] {M : Shape} {ρ : ℝ}
     (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) (γ : α → J →₀ ℕ) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1)
    (T : J → Series (Letter M)) (ht : ∀ j, ‖T j‖ ≤ 1)

    (D : K → Series (Letter M)) (b : ι → K) (physical : Physical V)

def birth (v : α → ℂ) := fresh D b (fun x => subst (output V P μ γ v x) T)

def Match (v : α → ℂ) (ρ : ℝ) : Prop :=
  ∀ c : SU, ∀ᶠ p : Frames M × Field M in 𝓝 ((fun _ => c),1),
    Rotated V P (decorated γ T v (angular ρ (rotate p.1 p.2)))
      (decorated γ T v (angular ρ p.2))

include dim row slack hv ht physical
theorem pairs {u w : Letter M → ℝ} (hu : Scalar.fitsUnit u)
    (hw : Scalar.fitsUnit w) (dd : ∀ y, Scalar.value (D y) u = Scalar.value (D y) w)
    (rot : Rotated V P (decorated γ T v u) (decorated γ T v w)) (y : K) :
    Scalar.value (birth V P μ γ T D b v y) u =
    Scalar.value (birth V P μ γ T D b v y) w :=
  Link.paired D b _ hu hw dd (equal V P μ dim row slack γ hv T ht physical hu hw rot) y

/-- Before applying a Ward estimate, only the unmasked exponential
on real standardized balls must be matched. No separate conditions on
individual monomials, masked expectations or deletion logarithms. -/
theorem born [Fintype K] (dd : ∀ y, Gauge (D y) ρ)
    (rot : Match V P γ T v ρ) (y : K) :
    Scalar.value (birth V P μ γ T D b v y) 0 = 0 ∧
    Gauge (birth V P μ γ T D b v y) ρ := by
  refine ⟨Scalar.centered_trim _,fun c => ?_⟩
  filter_upwards [sides (M := M) ρ c,in_germ ρ D dd c,rot c] with p hp hd hr
  exact pairs V P μ dim row slack γ hv T ht D b physical hp.1 hp.2 hd hr y

end
end YMCS.OutputRow
