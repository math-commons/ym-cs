import TiltSingle
import TiltExchange
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open MeasureTheory Gibbs Conditioned Function
variable {ι J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R b N : ℝ} {A : Conditioning.Cover ι J N} {G : (ι → E) → ℂ}
    {proj : ι → J} {m : ℕ}
variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

structure Test (μ : Measure E) (A : Conditioning.Cover ι J N) (b R : ℝ)
    (G : (ι → E) → ℂ) : Prop where
  zero : G 0 = 0
  law : ∃ H, LogDisk (product μ R) G H (3*Fintype.card ι)
  controlled : ∀ w : ℝ, |w| ≤ 4 → ∃ H, Tame A b R (along w G) H

open Vertices

lemma test {α : Type} [Countable α] [LinearOrder ι]
    {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
    (r : Room P) (t : Local V P v A b) (c : Coordinates V)
    (dim : Module.finrank ℝ E = 3) (h : 0 ≤ b) :
    Test μ A b (P.δ/P.t) (profile V P v) := by
  refine ⟨profile_zero,⟨_,disk μ r t c dim⟩,?_⟩
  intro w p
  obtain ⟨H,y⟩ := control r t c h w p
  refine ⟨H,?_⟩
  convert y _ (radius_one P) le_rfl using 1

variable [Fintype J] [DecidableEq J]

theorem Test.diagonal (t : Test μ A b R G) (r : 0 < R) (p : 0 ≤ b)
    (dim : Module.finrank ℝ E = 3) (zero : ∀ i, A.d i i = 0)
    (deg : Sheets.Degree A.proj m) (q : EqualCopies A.proj R G)
    (cap : R^2 ≤ Real.exp (b*N/2)) :
    Diagonal (product μ R) (product μ R) (pull A.proj) m G
      (Fintype.card ι*(32*R^2*Real.exp (-(b*N/2)))) := by
  intro w hz
  obtain ⟨H,y⟩ := t.controlled w hz
  exact Sheets.capped y zero deg (q.exchange t.law.choose_spec.cont w) μ dim r p cap

end TiltDisk
end YMCS.SignedCover
end
