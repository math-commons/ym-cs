import ParityProfileCap
/-!
# One nonzero sampling amplitude for the entire ladder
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

def volumePrice := ∑ i, totalPrice (t.tests i)
def amplitude := z^3/(z^3+4*t.volumePrice)

lemma volume_nn : 0 ≤ t.volumePrice := sum_nonneg fun i _ => price_nonneg (t.tests i)

theorem admissible : 0 < t.amplitude ∧ t.amplitude ≤ 1 ∧
    4*t.amplitude*t.volumePrice ≤ z^3 := by
  have p := t.positive
  have q := t.volume_nn
  have u : 0 < z^3+4*t.volumePrice := by positivity
  rw [amplitude]
  refine ⟨by positivity,(div_le_one u).mpr (by linarith),?_⟩
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ u]
  nlinarith only [sq_nonneg (z^3)]

variable (q : t.Readings)

def sampledMain (i : Fin (h.n+1)) :=
  applyMatrix (q i) (Flow.sample (t.system i) (t.chart q i) t.amplitude)

theorem measured_total :
    ∑ i, |t.sampledMain q i - t.main q i| ≤ z^3 := by
  obtain ⟨d,b,c⟩ := t.admissible
  obtain ⟨v⟩ := t.expansions
  rw [volumePrice,mul_sum] at c
  exact (sum_le_sum fun i _ =>
    Flow.sampled (s:=t.system i) (v i) (t.chart q i) (q i) t.amplitude d b).trans c

lemma measured_partial (B : Finset (Fin (h.n+1))) :
    |∑ i ∈ B, (t.sampledMain q i - t.main q i)| ≤ z^3 :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun _ _ _ => abs_nonneg _)).trans (t.measured_total q))

#print axioms admissible
#print axioms measured_total
#print axioms measured_partial
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
