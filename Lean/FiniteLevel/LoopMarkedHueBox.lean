import LoopMarkedHueMean
/-!
# The sign changes and cyclic rotation preserve the low box
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}
open Matrix Comparison Stable YMCS.MeanSeries
variable {t b ε δ ξ : ℝ} {m H₀ R K : ℝ} {s₀ s : Scale l m H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {E : Branch l M β τ A}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (g : SU) {u : Row M} (hu : ‖u‖ ≤ b) (hg : ‖spinRow g u‖ ≤ b)
   (W : CoreForm E t u) (V : CoreForm E t (spinRow g u))
open MeasureTheory
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open YMCS.Triple
variable (he : 0 < ε) (d : 0 < δ)

def FitsBox (g : SU) := ∀ (v : T) (j : Axis), ∃ i, |Colour.adjoint g v j| = |v i|

lemma fits_half (a : Axis) : FitsBox (halfturn a) := by
  intro v j
  refine ⟨j,?_⟩
  rw [halfturn_coord]
  split <;> simp

lemma wheel_coord (v : T) (j : Axis) : Colour.adjoint wheel v (j+1) = v j := by
  conv_lhs => rw [decompose v,map_sum]
  simp only [map_smul,cycle_generator]
  simp
  rw [sum_eq_single j]
  · simp [unit]
  · intro i _ ne
    simp [unit,ne]
  simp

lemma fits_wheel : FitsBox wheel := by
  intro v j
  exact ⟨j-1,by rw [← wheel_coord v (j-1),sub_add_cancel]⟩

include hu in
lemma fits_spin (a : FitsBox g) : ‖spinRow g u‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).mpr ?_
  rintro ⟨e,j⟩
  obtain ⟨i,w⟩ := a (channels u e) j
  rw [Real.norm_eq_abs,spinRow,w]
  exact (norm_le_pi_norm u (e,i)).trans hu

#print axioms fits_half
#print axioms wheel_coord
#print axioms fits_wheel
#print axioms fits_spin
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
