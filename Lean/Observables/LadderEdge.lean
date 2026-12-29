import LadderWindow

/-!
# Simultaneous bounds for the rejected part and the output exterior
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}



variable {β s : ℝ} {W : Laws N} {I₀ J₀ : Laws (fine l M)}

structure EdgeToll (p : Setup l τ k) (ρ : ℝ) (i : ℕ) (β : ℝ)
    (J₀ : Laws (fine l M)) (c : Comparison.Cut l M) (hs : 0 ≤ s) : Prop where
  rejected : relativeMass l k (fine l M) β i ((c.fail hs).variation J₀) ≤
    exp (-(reduced l ρ/8*β))
  outside : relativeMass l k (fine l M) β i
    ((Test.back (Comparison.Cut.whole l M) hs (Forest.exterior M p.r₀)).variation J₀) ≤
    exp (-(reduced l ρ/8*β))

lemma edge_toll (hl : 2 ≤ l.val) (h : 0 < ρ)
    (old : GridReceipt p γ K A C ρ i β W I₀ J₀)
    (w : PreparedAt p Q D V A ρ m (β/l.val) M)
    {c : Comparison.Cut l M} (hs : 0 ≤ s) (eq : s = β/l.val/τ)
    (pass : Forest.Forward c p.r₀ p.r₀)
    (next : GridReceipt p γ K A C ρ (i+1) (β/l.val) W
      (I₀.out (Comparison.Cut.whole l M) hs) (J₀.out c hs)) :
    EdgeToll p ρ i β J₀ c hs := by
  have e : (l.val:ℝ)*(β/l.val) = β := mul_div_cancel₀ _ (by positivity)
  have y := (w.back _ le_rfl).fail hl p.small.le (n:=i) (I:=I₀) (J:=J₀) (W:=W)
    (by rw [e]; exact old.history) w.tall w.vol pass hs eq
  rw [e] at y
  refine ⟨old.paid.events _ (relax_test y (mul_le_mul_of_nonneg_right
    (reduced_le l h) old.pos.le)),old.paid.events _ ?_⟩
  have v := next.rare
  rw [Test.rare,Test.empty,Test.pair,← reduced_fix,e] at v
  exact v

lemma beta_before (l : ℕ+) (p : 0 < β/l.val) : β/l.val ≤ β :=
  (le_mul_of_one_le_left p.le (show (1:ℝ) ≤ l.val by exact_mod_cast l.pos)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

lemma size_before (l : ℕ+) (w : WindowSize a V (β/l.val) M) :
    WindowSize a V β (fine l M) := by
  have t := enlarge_window w l
  rwa [mul_div_cancel₀ _ (by positivity)] at t

#print axioms edge_toll
#print axioms beta_before
#print axioms size_before

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
