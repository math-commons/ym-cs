import PhysicalReserve
import LocalProfile
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Comparison Comparison.Window
open scoped Matrix.Norms.L2Operator
variable {E : Branch l M β τ A} {m H α : ℝ} {w : Allowance} {s : Layer t}
variable {δ ε : ℝ} {V : Field M} {D₀ : Window l M}

structure Nested {U : Field (fine l M)} (w : Allowance) (D₀ : Window l M)
    (W : Form (Slice.bare l M τ A V U)) (ε δ : ℝ) : Prop where
  identifies : Identifies D₀ W ε (δ/ε)
  center : U ∈ region (fine l M) w
  high : ∀ X ∈ balls l M (δ/ε), Comparison.displaced W ε X ∈ region (fine l M) w

structure WindowStep (w z : Allowance) (E : Branch l M β τ A) (D₀ : Window l M)
    (ε δ : ℝ) : Prop where
  forms : ∀ V ∈ region M z, Nonempty
    (Form (Slice.bare l M τ (normalizedAction β A) V (E.center V)))
  exact : ∀ V ∈ region M z, ∀ W : Form
    (Slice.bare l M τ (normalizedAction β A) V (E.center V)), Nested w D₀ W ε δ

theorem make_window (u : Kinetic E m H s.next.q r D) (g : 0 < m) (k : 0 < H)
    (f : Rooted E s.next.q α K) (o : 0 < α) (z : Margin w K δ) (p : 0 < ε) (a : 0 < δ)
    (c : Overlap E s.next.q s.d) (n : Reserve w s) :
    ∃ D₀ : Window l M, WindowStep w s.next E D₀ ε δ := by
  have data₀ (V) (v : V ∈ region M s.next) :=
    And.intro (interior_region v) (u.localAt V (interior_region v))
  obtain ⟨D₀,h⟩ := Comparison.actual_domain E (region_compact M s.next) data₀
    u.matched g k ε (δ/ε)
  refine ⟨D₀,?_,?_⟩
  · intro V v
    obtain ⟨W,_⟩ := (u.matched.2.2.1 _ (interior_region v)).2
    exact ⟨W⟩
  intro V v W
  have j := small_mono (c.inside V (interior_region v)).1 n.1
  have b₀ {X : Modes l M} (x : X ∈ balls l M (δ/ε)) :=
    bounded_offset (f _ (interior_region v) W) o p a.le x
  refine ⟨h V v W (fun X x i => (b₀ x i).trans z.1),
    fits_region (small_mono j (by have := w.real; linarith)),?_⟩
  exact fun X x => fits_region (z.2 j (offset W ε X) (b₀ x))

end
end YMCS.Torus.Vacuum.Slice.Continuation
