import SeriesGerm
import SpectralCriterion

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

open WilsonFree

def RealSymmetric (V : SeriesMat l M) :=
  Vᵀ = V ∧ ∀ i j, reflected (V i j) = V i j

lemma real_symmetric (a : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u,
    ∃ T : Op l M, T.IsSymmetric ∧ Jacobian.read (unitPoint u hu) V = mat T) :
    RealSymmetric V := by
  constructor
  · ext i j : 2
    apply germ_ext
    filter_upwards [a] with u k hu
    obtain ⟨S,m,e⟩ := k hu
    have p := transpose m
    rw [← e] at p
    exact congrArg (fun X => X i j) p
  intro i j
  apply germ_real
  filter_upwards [a] with u k hu
  obtain ⟨S,m,e⟩ := k hu
  change star (Jacobian.read (unitPoint u hu) V i j) = Jacobian.read (unitPoint u hu) V i j
  rw [e,mat,Matrix.of_apply]
  simp

theorem left_symmetry (a : readsLeft B t m Λ Z) : RealSymmetric Z := by
  apply real_symmetric
  filter_upwards [a] with u d hu
  obtain ⟨W,_,w⟩ := d hu
  exact ⟨_,W.symm,w⟩

theorem root_symmetry (a : readsRoot B t m Λ Z V) : RealSymmetric V := by
  apply real_symmetric
  filter_upwards [a] with u d hu
  obtain ⟨W,_,_,w⟩ := d hu
  exact ⟨_,HighForm.symmetric W.symm,w⟩

lemma real_entries (a : RealSymmetric Z) (p : RealPoint v) (i j : Slot l M) :
    star (Jacobian.read v Z i j) = Jacobian.read v Z i j := by
  change star (evaluate v (Z i j)) = evaluate v (Z i j)
  rw [← reflect_eval v p,a.2]

lemma real_center (a : ReadsCenter B t Y) (i : Slot l M) :
    reflected (Y i) = Y i := by
  apply germ_real
  filter_upwards [a] with u w hu
  rw [w hu]
  simp

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
