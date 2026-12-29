import TiltCover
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

/-- The input is the actual packet, including its scalar factor. -/
def Certified (μ : Measure E) (A : Conditioning.Cover ι J N) (b R : ℝ)
    (f : (ι → E) → ℂ) : Prop :=
  f 0 ≠ 0 ∧ ∃ G, Test μ A b R G ∧ ∀ x ∈ box ι R, f x = f 0 * exp (G x)

def Copies (proj : ι → J) (R : ℝ) (f : (ι → E) → ℂ) :=
  ∀ i j, proj i = proj j → ∀ y ∈ box J R, ∀ z ∈ closedBall (0:E) R,
    f (update (pull proj y) i z) = f (update (pull proj y) j z)

omit [Fintype ι] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [MeasurableSpace E]
    [BorelSpace E] [InnerProductSpace ℝ E] in
lemma copies_of_raw (e : Copies proj R f) (p : f 0 ≠ 0)
    (g : ∀ x ∈ box ι R, f x = f 0 * exp (G x)) :
    EqualCopies proj R G := by
  intro i j q y hy z hz
  apply mul_left_cancel₀ p
  rw [← g _ (inside (pull_in hy proj) i hz),← g _ (inside (pull_in hy proj) j hz)]
  exact e i j q y hy z hz

omit [DecidableEq ι] in
lemma sum_packet (p : 0 < R) (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : ∀ x ∈ box ι R, f x = f 0 * exp (G x)) :
    (∫ x, f x ∂product μ R) = f 0 * ∫ x, exp (G x) ∂product μ R := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(cube (I := ι) μ p).full] with x hx
  exact g x hx

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    [MeasurableSpace E] [BorelSpace E] in
lemma convex_cube : Convex ℝ (box ι R (E := E)) :=
  fun _ hx _ hy _ _ a b h i => convex_closedBall (0:E) R (hx i) (hy i) a b h

end TiltDisk
end YMCS.SignedCover
end
