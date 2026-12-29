import ReadBoundary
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
variable (rate : s₀ ≤ r*(1/l.val)) (T : Fields M)
  (cut : Rows (fineMark M) (fineMark M) hr c T) (small : c ≤ 1)
  (ang : ConversionAt Angular.test (t/2) T)
  (p₀ : 0 < t) (pos : 0 < σ) (edgeCost : Real.exp (r*3) * (σ⁻¹*(t/2)) ≤ 1)
variable {F₀ : Axis → Series Axis} (rc : ScoreRows.Recipe σ b F₀)
  (hb : 0 < b) (hz : 0 ≤ D) (sm : D ≤ b)
  (Z : Displacement l M) (paid : Rows (markAt l M) (TwoFields.corners l M) hs D Z)

def scaledRows (Z : Displacement l M) (b : ℝ) : WilsonFree.Input (fine l M) (AngleSlot M) :=
  fun e i => if h : marked l M e then 0 else b⁻¹ • Z (⟨e,h⟩,i)

def centreAngles (Z : Displacement l M) (b : ℝ) (F : Axis → Series Axis) :
    WilsonFree.Input (fine l M) (AngleSlot M) :=
  fun e i => subst (F i) (scaledRows Z b e)

include hb paid sm in
theorem scaled_bound :
    WilsonFree.Fits (TwoFields.corners l M) hs (scaledRows Z b) 1 := by
  intro e i
  rw [scaledRows]
  split
  · rw [zeroCost]; exact zero_le_one
  next h =>
    rw [scaleCost,abs_of_pos (inv_pos.mpr hb)]
    exact (inv_mul_le_iff₀ hb).mpr (by rw [mul_one]; exact (paid (⟨e,h⟩,i)).trans sm)

include hb paid sm rc in
lemma centre_bound :
    WilsonFree.Fits (TwoFields.corners l M) hs (centreAngles Z b F₀) 1 :=
  fun e i => attach_one hs rc _ _ _ (scaled_bound hs hb sm Z paid e) i

include hb paid sm rc in
theorem read_centre (v : InputValue M) (y : Space2 l M)
    (a : ∀ j, evaluate v (Z j) = (y j.1 j.2:ℂ)) :
    ∃ z, WilsonFree.Reads (centreAngles Z b F₀) v z ∧ WilsonFree.chart σ z = rawPoint y := by
  have e (j i) : evaluate v (scaledRows Z b j i) = ((b⁻¹ • fill y j) i:ℂ) := by
    rw [scaledRows,fill]
    split
    · simp
    rw [map_smul,a,Complex.real_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have q (j) := read_one hs rc _ _ _ (scaled_bound hs hb sm Z paid j) v _ (e j)
  refine ⟨fun j => parameter σ (b • (b⁻¹ • fill y j)),
    ⟨fun j => (q j).1, fun j => (q j).2.1⟩,?_⟩
  funext i
  have k := (q i).2.2
  rw [smul_inv_smul₀ hb.ne'] at k
  simp only [smul_inv_smul₀ hb.ne']
  exact k
end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
