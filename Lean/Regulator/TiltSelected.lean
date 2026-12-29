import TiltActual
import TiltParam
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
variable {f : (ι → E) → ℂ} {r : ℝ}


/-- Mark the value of the particular logarithm introduced by the convergent
expansion. This value, including its imaginary part, varies continuously. -/
def Selected (μ : Measure E) (A : Conditioning.Cover ι J N) (b R : ℝ)
    (f : (ι → E) → ℂ) (h : ℂ) :=
  f 0 ≠ 0 ∧ ∃ G H, Test μ A b R G ∧ LogDisk (product μ R) G H (3*Fintype.card ι) ∧
    H I = h ∧ ∀ x ∈ box ι R, f x = f 0 * exp (G x)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma Selected.certified {h : ℂ} (y : Selected μ A b R f h) : Certified μ A b R f := by
  obtain ⟨w,G,_,t,_,_,e⟩ := y
  exact ⟨w,G,t,e⟩

end TiltDisk
end YMCS.SignedCover
end
