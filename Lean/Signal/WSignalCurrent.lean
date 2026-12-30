import WSignalCoherent
/-!
# An arbitrary real combination of actual oriented bond currents
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum (MatrixAt Realized volumePair mixed)
variable {ι : Type} [Fintype ι] {r : ℕ}
    (V : ι → Panel.Family N n) (e : Fin r ≃ ι × Fin n)
    (a : ι → ℝ)
    (P : Fin i → MatrixAt r)
    (D : ι → ι → Fin i → MatrixAt (n+n))

def bondFunctional (y : Site N) (d : Dir) : Fields N →ₗ[ℝ] ℝ :=
  { toFun := fun x => directed x y d
    map_add' := by
      intro x z
      simp only [directed,Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro a x
      simp only [directed,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      split <;> ring }

def current (C : Panel.Family N n) := ∑ j, bondFunctional (C.x j) (C.dir j)
def source (V : ι → Panel.Family N n) (a : ι → ℝ) := ∑ x, a x • current (V x)

lemma current_eq (x : Fields N) :
    current C x = ∑ j, directed x (C.x j) (C.dir j) := by
  simp [current,LinearMap.sum_apply,bondFunctional]

lemma source_eq (x : Fields N) :
    source V a x = ∑ j, a j * ∑ u, directed x ((V j).x u) ((V j).dir u) := by
  simp [source,LinearMap.sum_apply,current_eq]

lemma source_reads (t b : ℝ) :
    Reader (joined V e) t b (weight e a) (source V a) := by
  apply read_by_slots
  intro x
  rw [source_eq,reflow e]
  simp only [weight,joined,e.apply_symm_apply,mul_sum]

#print axioms current_eq
#print axioms source_eq
#print axioms source_reads
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
