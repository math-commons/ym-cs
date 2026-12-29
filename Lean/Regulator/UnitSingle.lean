import UnitStart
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

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

theorem PlainWindow.single (r : PlainWindow p γ D σ T₀)
    (d : Along p (p.dataAt γ D)) (f : p.B ≤ F) (u : 0 < σ)
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (n : ℕ) (i : LawIndex) :
    ∃ β : ℂ, β ≠ 0 ∧ ∀ j : ℕ, (∀ k, j ≤ k → InRange σ T₀ F k) →
      ∀ {M : Shape} {J : Laws M}, ReadAt p γ D M F n J → SideFloor 1 j M →
        UnitCost σ j M (component J i 1) β := by
  have v (M : Shape) : phaseLaw p γ D F n i M ≠ 0 := by
    obtain ⟨_,a⟩ := valid_example d f n M
    exact alive w p.room.live p.room.strict a i
  obtain ⟨β,g⟩ := r.selector d f u n i v
  refine ⟨β,?_,?_⟩
  · obtain ⟨m,t⟩ := starting u T₀ F
    apply (g m t).live
    unfold extract alternate
    exact div_ne_zero (div_ne_zero (v _) (v _)) (pow_ne_zero _ (div_ne_zero (v _) (v _)))
  intro j a M J x y
  have h := a j le_rfl
  have b : component J i 1 ≠ 0 := by
    obtain ⟨_,z⟩ := x
    exact alive w p.room.live p.room.strict z i
  have c := site_estimate (M := M) (W := phaseLaw p γ D F n i) (σ := σ) j b
    (fun N => r.cross h.1 h.2.1 d f x (valid_example d f n N) i y)
  apply (c.trans ((g j a).power (volumeNat M))).weaken
  rw [cast_vol,unitCharge]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.2.2.1 (Forest.count_pos M).le)
    le_rfl).trans_eq (by ring)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
