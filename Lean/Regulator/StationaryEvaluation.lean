import StationaryPrice
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.SpectralRows
variable (g₁ : Frames M) (j₁ : Free l M)
  (Z₁ Z₂ : Matrix (Slot l M) (Slot l M) ℂ)
variable {Z : SeriesMat l M} {C₀ q₀ : ℝ}
  (v₁ v₂ : Value (AngleSlot M →₀ ℕ))
  (a : 0 ≤ C₀) (q₁ : 0 ≤ q₀)
  (sp : Spectral B t m Λ C₀ q₀ hr Z)
open Conversion YMCS.Ward
variable (T : Fields M) (cut : Rows (fineMark M) (fineMark M) hr c T)
  (small : c ≤ 1) (ang : ConversionAt Angular.test (t/2) T)
variable (ht : 0 < τ) (p₀ : 0 < t) {V₀ : Field M} {U₁ : Field (fine l M)}

def StationTest (A₁ : Field (fine l M) → ℝ) (β₁ τ₁ t : ℝ) (Z : SeriesMat l M) (T : Fields M)
    (U : Field M) (V : Field (fine l M)) :=
  ∃ (w : InputValue M) (W₁ : Form (bare l M τ₁ (normalizedAction β₁ A₁) U V)),
    Jacobian.read w Z = mat W₁.op ∧
    ∀ F, Scalar.value (subst F (front T)) (Link.angular (t/2) U) = evaluate w F

include cut small ang in
lemma read_enter (hu : Box u) (hw : Box (enter t u)) (F : OutputSeries M) :
    Scalar.value (subst F (front T)) u = evaluate (unitPoint _ hw) F := by
  have g := front_bound hr (2:ℕ+) cut small
  have n := row_norm _ _ _ _ g
  have d := apply_rows n hu hw (front_real ang u hu) F
  rw [eval_eq _ _ hu,eval_eq _ _ hw] at d
  rw [← Scalar.read _ _ hu]
  exact d

include p₀ cut small sp ang in
theorem evaluate_centers :
    ∀ᶠ U in 𝓝 (1 : Field M), StationTest A β τ t Z T U (B.center U) := by
  obtain ⟨V,_,_,f⟩ := sp.root
  have p := angle_tends (M := M) (half_pos p₀)
  filter_upwards [((enter_limit M t).comp p).eventually f,
    Link.inside (M := M) (t/2),enter_recovers p₀] with U e hu j
  have hw := enter_box ang _ hu (fun i => (row_norm _ _ _ _ cut i).trans small)
  obtain ⟨W,_,a,_⟩ := e hw
  let w := unitPoint (enter t (Link.angular (t/2) U)) hw
  have r : ∃ W₁ : Form (leftAction B (atField t (enter t (Link.angular (t/2) U)))),
      Jacobian.read w Z = mat W₁.op := ⟨W,a⟩
  unfold leftAction at r
  rw [j] at r
  obtain ⟨W₁,h₁⟩ := r
  exact ⟨w,W₁,h₁,read_enter hr _ T cut small ang hu hw⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
