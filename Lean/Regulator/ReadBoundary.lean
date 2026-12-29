import CornerAlphabet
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

def wall (l : ℕ+) (σ t : ℝ) (u : AngleSlot M → ℝ) : Space (fine l M) :=
  fun e => if crossing l M e then σ⁻¹ • ((t/2) • assemble M u (down l M e)) else 0

lemma wall_reads (pay : WilsonFree.Fits (TwoFields.corners l M) hs (boundary l M σ t) 1) (hu : Box u) :
    WilsonFree.Reads (boundary l M σ t) (unitPoint u hu) (wall l σ t u) := by
  have f (e i) : evaluate (unitPoint u hu) (boundary l M σ t e i) =
      ((wall l σ t u e i:ℝ):ℂ) := by
    rw [wall,boundary]
    split
    · rw [map_smul]
      change (σ⁻¹ * (t/2)) • evaluate _ (letter _ (1:ℂ)) = _
      rw [letter_eval,mul_one,Complex.real_smul,Pi.smul_apply,Pi.smul_apply]
      simp only [smul_eq_mul,Complex.ofReal_mul,mul_assoc]
      rfl
    simp
  refine ⟨?_,f⟩
  intro e i
  have h := (contract (unitPoint u hu) (boundary l M σ t e i)).trans
    ((boundNorm _ _).trans (pay e i))
  change ‖evaluate (unitPoint u hu) (boundary l M σ t e i)‖ ≤ 1 at h
  rw [f,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

include pos in
theorem wall_field (hu : Box u) (ds : Disk t J₀) :
    WilsonFree.chart σ (wall l σ t u) = spread l (lift (atField t (enter t u))) := by
  rw [ds.lift M u hu]
  funext e
  rw [WilsonFree.chart,wall,spread]
  split
  · exact Fermion.undo pos _
  · change Angular.put (σ • (0:Angular.R)) = 1
    rw [smul_zero,Angular.put_zero]

include pos in
theorem represent_boundary (ds : Disk t J₀)
    (pay : WilsonFree.Fits (TwoFields.corners l M) hs (boundary l M σ t) 1) :
    ∀ᶠ U in 𝓝 (1 : Field M), ∀ hu : Box (Link.angular (t/2) U), ∃ y,
      WilsonFree.Reads (boundary l M σ t) (unitPoint _ hu) y ∧
      WilsonFree.chart σ y = spread l U := by
  filter_upwards [enter_recovers (M := M) ds.tiny] with U e hu
  refine ⟨wall l σ t (Link.angular (t/2) U),?_,?_⟩
  · exact wall_reads _ hs pay hu
  · rw [wall_field _ pos hu ds,e]

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
