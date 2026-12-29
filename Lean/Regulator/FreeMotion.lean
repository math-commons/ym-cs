import HaarEvaluation
import MovingWilson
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
variable (X : Frame.Motion l M) {s₀ ε : ℝ} (hs : 0 ≤ s₀)
  (g : Rows (markAt l M) (Conversion.mix l M) hs ε X) (hb : 0 < b)
  (hz : 0 ≤ ε) (sm : ε ≤ b)
  (v : Value (Letter l M →₀ ℕ)) (y : Space2 l M)
  (ey : ∀ j, evaluate v (X j) = (y j.1 j.2:ℂ))

def coords (b : ℝ) (X : Frame.Motion l M) : WilsonFree.Input (fine l M) (Letter l M) :=
  fun e i => if h : marked l M e then 0 else b⁻¹ • X (⟨e,h⟩,i)

include g hb hz in
lemma coords_fit :
    WilsonFree.Fits (Conversion.mix l M) hs (coords b X) (b⁻¹ * ε) := by
  intro e i
  rw [coords]
  split
  · rw [zeroCost]; positivity
  next h =>
    rw [scaleCost,abs_of_pos (inv_pos.mpr hb)]
    exact mul_le_mul_of_nonneg_left (g (⟨e,h⟩,i)) (inv_nonneg.mpr hb.le)

include g hb hz sm in
lemma unit_coords :
    WilsonFree.Fits (Conversion.mix l M) hs (coords b X) 1 :=
  (coords_fit X hs g hb hz).expand ((inv_mul_le_iff₀ hb).mpr (by rwa [mul_one]))

include g hb hz sm ey in
lemma read_coords : WilsonFree.Reads (coords b X) v (b⁻¹ • fill y) := by
  have d (e i) : evaluate v (coords b X e i) = (((b⁻¹ • fill y) e i:ℝ):ℂ) := by
    rw [coords,Pi.smul_apply,Pi.smul_apply,fill]
    split
    · simp
    rw [map_smul,ey,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  refine ⟨?_,d⟩
  intro e i
  have a := (contract v _).trans ((boundNorm _ _).trans (unit_coords X hs g hb hz sm e i))
  change ‖evaluate v (coords b X e i)‖ ≤ 1 at a
  rwa [d,Complex.norm_real,Real.norm_eq_abs] at a

def startAngles (σ : ℝ) (y : Space2 l M) (e : Site (fine l M) × Axis) :=
  (1/2:ℝ) • ScoreRows.parameter (σ/2) (fill y e)

def angles (b : ℝ) (F : Axis → Series Axis) (X : Frame.Motion l M) :
    WilsonFree.Input (fine l M) (Letter l M) :=
  fun e i => (1/2:ℝ) • subst (F i) (coords b X e)

variable {F : Axis → Series Axis} (d : ScoreRows.Recipe (σ/2) b F)
include g hb hz sm d in
lemma half_angles :
    WilsonFree.Fits (Conversion.mix l M) hs (angles b F X) (1/2) := by
  intro e i
  rw [angles,scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_of_le_one_right (by norm_num)
    (attach_one hs d _ _ _ (unit_coords X hs g hb hz sm e) i)
end Fermion
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
