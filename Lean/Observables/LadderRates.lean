import CapScheme

/-!
# A common allowance for an input rejection and a large-field output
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



lemma relax_test {W : Laws N} {X : Laws M} {f : Test M}
    (h : f.rare W X x) (b : y ≤ x) : f.rare W X y :=
  ⟨h.1.trans (exp_le_exp.mpr (neg_le_neg b)),h.2.trans (exp_le_exp.mpr (neg_le_neg b))⟩

lemma relax_tails (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T')
    (e : d ≤ ρ) (h : Schedule.tails ρ p.t₀ T plan) :
    Schedule.tails d p.t₀ T plan := by
  induction plan with
  | start => trivial
  | @next _ _ β _ _ _ _ _ _ _ _ _ _ ε past pos _ sq _ _ _ ih =>
    have a : 0 < β := pos_of_mul_pos_left (sq.symm ▸ (show 0 < (l.val:ℝ) by positivity))
      (sq_nonneg ε)
    exact ⟨ih h.1,relax_test h.2.1 (mul_le_mul_of_nonneg_right e a.le),h.2.2⟩

lemma short_balanced (pay : book.Balanced p.s₂ p.t p.L p.T n) (h : i ≤ n) :
    book.Balanced p.s₂ p.t p.L p.T i :=
  ⟨fun j a => pay.1 j (a.trans h),fun j a => pay.2 j (a.trans_le h)⟩

lemma plan_grid (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T')
    (prices : book.Balanced p.s₂ p.t p.L p.T n)
    (seq : ∀ j < n, RowStep l (z₀ j) (z₀ (j+1)))
    (sharp : Sharp l book p.C₂ p.C₃ n) (hi : i ≤ n)
    (small : Saving p D d (Forest.count v.grid/v.coupling^3) v.coupling A u)
    (paid : Schedule.ready u plan) :
    Comparison.Grid u (original z₀ k) I J v.coupling := by
  have eq := fixes_tag plan.run.tested
  have fit : Axial.Fits u l p.C₂ p.C₃ z₀ i := by
    subst v
    exact ⟨small.grow,small.charge,small.volume,small.room⟩
  exact propagate (fun j h => seq j (h.trans_le hi))
    (fun j h => sharp j (h.trans_le hi)) (short_balanced prices hi)
    p.room.live p.room.strict plan fit le_rfl paid

#print axioms relax_test
#print axioms relax_tails
#print axioms short_balanced
#print axioms plan_grid

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
