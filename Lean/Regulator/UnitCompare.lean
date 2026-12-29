import UnitCenters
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

lemma Across.near (h : Across p γ D σ T₀ F n i α) (j : ℕ)
    (b : T₀ ≤ j) (e : F ≤ exp (2*σ*j))
    (d : Along p (p.dataAt γ D)) (f : p.B ≤ F) :
    Adjacent (scaleCharge σ j) (extract (phaseLaw p γ D F n i) j) α := by
  have b₁ : Adjacent (8*((j+2:ℝ)^3 * exp (-(σ*j))))
      (extract (phaseLaw p γ D F n i) j) (extract (fun M => α ^ volumeNat M) j) := by
    exact extract_paid j fun M y q => (h.2 _ b e (valid_example d f n M) y).weaken
      (mul_le_mul_of_nonneg_right q (exp_pos _).le)
  rw [extract_exact _ h.1] at b₁
  apply b₁.weaken
  unfold scaleCharge
  have u := exp_pos (-(σ*j))
  have c : 0 ≤ (j+2:ℝ)^3 * exp (-(σ*j)) := by positivity
  linarith only [c]

lemma Across.limit (h : Across p γ D σ T₀ F n i α) (v : 0 < σ)
    (d : Along p (p.dataAt γ D)) (f : p.B ≤ F) :
    Tendsto (extract (phaseLaw p γ D F n i)) atTop (𝓝 α) := by
  obtain ⟨m,u⟩ := starting v T₀ F
  have a (j : ℕ) : ∃ y : ℂ, ‖y‖ ≤ ratioUnit σ ^ j ∧
      (m ≤ j → extract (phaseLaw p γ D F n i) j = α * Complex.exp y) := by
    by_cases e : m ≤ j
    · obtain ⟨x,y,s,_⟩ := u j e
      have b := v.le
      obtain ⟨z,c,t⟩ := (h.near j x (y.trans (exp_le_exp.mpr
        (by nlinarith [mul_nonneg b (Nat.cast_nonneg (α := ℝ) j)]))) d f).weaken s
      exact ⟨z,c,fun _ => t⟩
    exact ⟨0,by rw [norm_zero]; exact pow_nonneg (ratioUnit_pos σ).le _,fun q => (e q).elim⟩
  choose w c t using a
  have e := squeeze_zero_norm c
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ratioUnit_pos σ).le (ratioUnit_small v))
  have q := (Complex.continuous_exp.continuousAt.tendsto.comp e).const_mul α
  rw [Complex.exp_zero,mul_one] at q
  exact q.congr' ((eventually_ge_atTop m).mono fun j l => (t j l).symm)

theorem Across.unique (a : Across p γ D σ T₀ F n i α) (b : Across p γ D μ T₁ F n i β)
    (u : 0 < σ) (v : 0 < μ) (d : Along p (p.dataAt γ D)) (f : p.B ≤ F) : α = β :=
  tendsto_nhds_unique (a.limit u d f) (b.limit v d f)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
