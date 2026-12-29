import MovingAngles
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


namespace Fermion

variable {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  {F₀ : Axis → Series Axis} {b₁ : ℝ}
  (d : ScoreRows.Recipe (s₁.σ/2) b₁ F₀) (hb : 0 < b₁)
  (X Y₁ : Frame.Motion l M) (k₁ : ℤ)
  {N : WilsonFree.Coeff (fine l M) (Letter l M)}
  (pvt : WilsonFree.Pivot (Conversion.mix l M) s₁.r s₁.K s₁.recipe (angles b₁ F₀ X) N)
  (xi : Rows (markAt l M) (Conversion.mix l M) s₁.disk.data.pos.le b₁ X)
  (yi : Rows (markAt l M) (Conversion.mix l M) s₁.disk.data.pos.le (s₁.σ/2) Y₁)
  (v : Value (Letter l M →₀ ℕ)) (real : WilsonFree.RealPoint v)
  (y y₀ : Space2 l M)
  (ex : ∀ j, evaluate v (X j) = (y j.1 j.2:ℂ))
  (ey : ∀ j, evaluate v (Y₁ j) = (y₀ j.1 j.2:ℂ))

def costAt (k : ℤ) :=
  (k.natAbs:ℝ)*8*WilsonFree.size s₁.r s₁.K s₁.ρ*(1/2)

def logs (b₁ : ℝ) (F₀ : Axis → Series Axis)
    (N : WilsonFree.Coeff (fine l M) (Letter l M)) :=
  WilsonFree.allocation s₁.recipe k₁ (angles b₁ F₀ X) N (coords s₁.σ Y₁)

include xi hb d in
lemma make_pivot :
    ∃ N, WilsonFree.Pivot (Conversion.mix l M) s₁.r s₁.K s₁.recipe (angles b₁ F₀ X) N :=
  WilsonFree.pivot_exists s₁.recipe s₁.disk
    (half_angles X s₁.disk.data.pos.le xi hb hb.le le_rfl d)

include pvt yi in
theorem cost_row (i : Site (fine l M)) :
    cost (w (Conversion.mix l M) s₁.disk.data.pos.le {locate i})
      (logs s₁ X Y₁ k₁ b₁ F₀ N i) ≤ costAt s₁ k₁ := by
  have p := s₁.window.hp
  have f := coords_fit Y₁ s₁.disk.data.pos.le yi p (half_pos p).le
  rw [show s₁.σ⁻¹ * (s₁.σ/2) = 1/2 by field_simp] at f
  exact WilsonFree.allocated_cost pvt k₁ (by norm_num) le_rfl f i

include pvt xi yi hb d real ex ey in
theorem read_logs :
    determinant k₁ (rawPoint y) ≠ 0 ∧
    determinant k₁ (displace l M (rawPoint y) y₀.ofLp) ≠ 0 ∧
    Complex.exp (∑ i, evaluate v (logs s₁ X Y₁ k₁ b₁ F₀ N i)) =
      determinant k₁ (displace l M (rawPoint y) y₀.ofLp) / determinant k₁ (rawPoint y) := by
  have p := s₁.window.hp
  have h := s₁.disk.data.pos.le
  obtain ⟨q,e⟩ := read_angles X h xi hb hb.le le_rfl v y ex d
  have f := unit_coords Y₁ h yi p (half_pos p).le (by linarith)
  have g := read_coords Y₁ h yi p (half_pos p).le (by linarith) v y₀ ey
  have a := WilsonFree.allocated_value pvt k₁ f real q g
  rw [still y e,displaced y y₀ p e] at a
  exact a
end Fermion
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
