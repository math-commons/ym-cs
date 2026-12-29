import StationaryRatioPairs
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

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)
variable (k₁ : ℤ) {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  (ds : Disk t J₀) (ang : J₀*t ≤ 1) (ht : 0 < τ)
  (dr : s₁.r ≤ r*(1/l.val))

def BudgetAt (s₁ : Scale l m₁ H₁) (r D R E t : ℝ) :=
  Real.exp (r*3) * (s₁.ρ⁻¹*(t/2)) ≤ 1 ∧
  ∃ b, 0 < b ∧ sizeAt l r D R E t ≤ b ∧ ∃ F₀, ScoreRows.Recipe s₁.ρ b F₀

lemma budget_at (D R E r : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t, 0 < t → t ≤ ρ → BudgetAt s₁ r D R E t := by
  obtain ⟨b,p,F,e⟩ := ScoreRows.recipe s₁.recipe.pos
  have vanish (x : ℝ) {a : ℝ} (y : 0 < a) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ*|x| ≤ a := by
    have z : Continuous (fun u : ℝ => u * |x|) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((z.tendsto 0).eventually
      (ge_mem_nhds (by simpa using y)))
  filter_upwards [vanish (Real.exp (r*3) * s₁.ρ⁻¹ / 2) one_pos,
    vanish (E + upper l r D R / 8) p] with ρ h k t f a
  have w (x : ℝ) : t*x ≤ ρ*|x| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) f.le).trans (mul_le_mul_of_nonneg_right a (abs_nonneg _))
  refine ⟨?_,b,p,(w _).trans k,F,e⟩
  exact (show Real.exp (r*3) * (s₁.ρ⁻¹*(t/2)) = t * (Real.exp (r*3)*s₁.ρ⁻¹/2)
    by ring).trans_le ((w _).trans h)

include ds ang dr h old ht in
theorem stationary (g : BudgetAt s₁ r D R E t)
    (rep : ReadsCenter B t Y)
    (cp : Rows loc (rawMark l M) h.le (sizeAt l r D R E t) Y) :
    ∃ X, Eligible s₁.disk.data.pos t (localCost s₁ k₁) X ∧ RelativeGerm t k₁ (spread l) B.center X := by
  obtain ⟨T,p,u⟩ := (ds.errors M r h.le).1
  obtain ⟨d,b,z,w,F,rc⟩ := g
  have wb := boundary_cost (M := M) h.le s₁.disk.data.pos.le dr ds.tiny s₁.recipe.pos d
  have re := represent_boundary s₁.disk.data.pos.le s₁.recipe.pos ds wb
  obtain ⟨cost,q⟩ := centre_represents h.le B Y s₁.disk.data.pos.le dr T p ang u ds.tiny rc z w rep cp
  exact same_grid B old k₁ s₁ cost re q ht wb

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
