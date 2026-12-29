import AxialFaces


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


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Axial

variable (x : Site (fine l M)) (i j : Axis) (n : ℕ)

lemma evaluate_raw (k : Axis) (u : Row M) :
    pairing (fieldAt B k x i) u = fill (response B (assemble M u)) (x,i) k := by
  have t : u = ∑ j, u j • Pi.single j (1:ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have e := congrArg (fun v => response B (assemble M v)) t
  simp only [map_sum,map_smul] at e
  unfold pairing fieldAt unrotated
  by_cases q : marked l M (x,i)
  · simp [fill,q]
  simp only [fill,dif_neg q]
  let X := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) ⟨(x,i),q⟩)
  change _ = X (response B (assemble M u))
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

def Straight (B : Branch l M β τ A) (r D : ℝ) :=
  ∀ y j k, mass l r (start l y) (part (start l y) j l.val (fieldAt B k)) ≤ D

def rawPrice (l : ℕ+) (r c D : ℝ) :=
  costAt l r ((l.val:ℝ)⁻¹*c) (D * YMCS.Ward.Path.ratio l * YMCS.Ward.Path.ratio l * faceStart r) 3

include hr in
theorem representative (e : Extension B r D) (g : Straight B r c) :
    ∃ P S, Representative B P S r (rawPrice l r c D) := by
  have w (k : Axis) (y : Site M) (i : Axis) :
      mass l r (start l y) (avg (start l y) i (fieldAt B k)) ≤ (l.val:ℝ)⁻¹*c := by
    rw [avg,times _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (g _ _ _) (by positivity)
  choose p q h using fun k => interpolate (fieldAt B k) hr (bend hr B e k) (w k)
  refine ⟨fun x k => p k x,fun i k => turn (fieldAt B k) (p k) i.1 i.2,
    fun y k => q k y,fun i k => h k i.1 i.2,?_⟩
  intro i k u
  rw [← evaluate_raw B i.1 i.2 k u]
  simp only [pairing,turn,Pi.add_apply,Pi.sub_apply,sub_mul,add_mul,
    sum_sub_distrib,sum_add_distrib]
  rfl

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
