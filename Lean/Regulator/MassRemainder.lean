import MassBare
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Coupling
variable {m : ℕ+} {B γ A : ℝ}

def Charges (p : Setup l τ k) (M : Shape) (F : ℝ) (n : ℕ)
    (x : ℕ → ℝ) (y : ℝ) :=
  ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid) (T : Profile (z n).grid),
    (z n).grid = M ∧ (z n).coupling = F ∧ x = u.offset ∧ y = J.mass ∧
    Nonempty (Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (inputGrid l n M) (F*l.val^n) k n (z n) I J T)

lemma Stopped.charges {x y : ℝ} (t : Stopped p M F n x y) :
    ∃ X, Charges p M F n X y ∧ X n = x := by
  obtain ⟨z,u,I,J,T,plan,b,g,r,s,_,_,_,_,e,v⟩ := t
  refine ⟨u.offset,⟨z,u,I,J,T,b,g,rfl,v,?_⟩,e.symm⟩
  rw [← r,← s]
  exact ⟨plan⟩

lemma Charges.zero {x : ℕ → ℝ} {y : ℝ} (h : Charges p M F n x y) : x 0 = 0 := by
  obtain ⟨_,u,_,_,_,_,_,e,_⟩ := h
  rw [e,u.offset_eq]
  simp

/-- One-sided comparison at a common resolution. The free real number
is the extensive contribution for the cube at this step. -/
def ChargeBound (w : ℝ) (n : ℕ) (x d h : ℕ → ℝ) (L : ℝ) :=
  ∃ err : ℕ → ℝ, (∑ i ∈ range n, err i) ≤ L ∧
    ∀ i < n, ∃ c : ℝ,
      x (i+1)-x i ≤ w*c + err i ∧
      c - (d (i+1)-d i) ≤ err i ∧
      h (i+1)-h i ≤ c/2 + err i

lemma ChargeBound.sum {w L : ℝ} {x d h : ℕ → ℝ} (s : ChargeBound w n x d h L)
    (v : 0 ≤ w) (a : x 0 = 0) (b : d 0 = 0) (c : h 0 = 0) :
    remainder w (x n) (d n) (h n) ≤ (1+22*w)*L := by
  let r := fun i => remainder w (x i) (d i) (h i)
  obtain ⟨err,u,g⟩ := s
  have q : (∑ i ∈ range n, (r (i+1)-r i)) ≤
      ∑ i ∈ range n, (1+22*w)*err i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨_,x₀,d₀,h₀⟩ := g i (mem_range.mp hi)
    unfold r remainder
    linarith only [x₀,mul_le_mul_of_nonneg_left d₀ v,mul_le_mul_of_nonneg_left h₀ v]
  have z : r 0 = 0 := by simp [r,remainder,a,b,c]
  rw [sum_range_sub,z,sub_zero,← mul_sum] at q
  exact q.trans (mul_le_mul_of_nonneg_left u (by positivity))

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
