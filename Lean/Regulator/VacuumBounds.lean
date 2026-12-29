import SpectralChange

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

variable {p₀ q₀ : ℝ}

variable (T : Op l M) {m γ D₁ : ℝ} {n₀ : ℕ}
open YMCS.SpectralRows

variable {Z V : SeriesMat l M} (v : Value (AngleSlot M →₀ ℕ))

variable {Λ q ε C₀ : ℝ}

lemma same_form (V : Form F) : V.op = W.op := by
  apply LinearMap.ext
  exact HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
    W.symm V.symm W.second V.second (Eventually.of_forall fun _ => rfl)

lemma widen_moment (z : Moment (anchor l M) T γ D) (k : D ≤ D₁) :
    Moment (anchor l M) T γ D₁ := by
  intro i x b a
  have p := (norm_nonneg _).trans (a i)
  simp at p
  exact (z i x b a).trans (mul_le_mul_of_nonneg_right k p)

lemma wider (p : 0 ≤ m) (s : Controls m K W) : Controls m (K+m) W := by
  intro v
  exact ⟨(s v).1,(s v).2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right p) (sq_nonneg _))⟩

lemma vacuum_bounds (u : ∀ᶠ V in 𝓝 1, Slice.Controlled B m Λ V) :
    Controls m Λ H := by
  have p := u.self_of_nhds
  unfold Slice.Controlled at p
  rw [center_one] at p
  obtain ⟨W,a⟩ := p
  intro v
  rw [← same_form H W]
  exact a v

include old in
theorem form_read (u : ∀ᶠ V in 𝓝 1, Slice.Controlled B m Λ V)
    {S : SeriesMat l M} (z : Represents B H t S) (a : ReadsCenter B t Y) :
    readsLeft B t m Λ (movingForm H Y S) := by
  filter_upwards [a,((lifting.comp (small_field t)).eventually u),
    left_germ B H old t z] with v d f g
  intro hv
  obtain ⟨W,e⟩ := f
  exact ⟨W,e,(read_moving H Y S (unitPoint v hv) (d hv)).trans (g hv W).symm⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
