import RotationRows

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

variable {a : ℝ} {k : Axis} {T : Series Index}
    (ha : 0 < a) (he : 0 < E) (hb : 0 < b)

abbrev Gauge (l : ℕ+) (M : Shape) :=
  (AngleSlot M → ℝ) → Site (fine l M) → Axis → ℝ

variable (Γ : Gauge l M) (y : Variables l M) (i : Edge l M)

def packet (η : ℝ) (Γ : Gauge l M) (y : Variables l M) (i : Edge l M) : Triple :=
  fun j => if j.1 = 0 then Γ y.1 i.1 j.2 else
    if j.1 = 1 then fill (highField B η 1 y.1 y.2) i j.2 else
    Γ y.1 (step i.1 i.2) j.2

def rotatedAngle (η b : ℝ) (Γ : Gauge l M) (y : Variables l M) (j : AngleSlot (fine l M)) :=
  b⁻¹ * Angular.get (product (b • packet B η Γ y j.1)) j.2

theorem identity (η b : ℝ) :
    product (b • packet B η Γ y i) =
      rotate (fun z => link (b • Γ y.1 z)) (rawPoint (highField B η b y.1 y.2)) i := by
  have h : b • highField B η 1 y.1 y.2 = highField B η b y.1 y.2 := by
    simp only [highField,atField,one_smul,map_smul,mul_one,smul_add,smul_smul,mul_comm b η]
  have u : part 0 (b • packet B η Γ y i) = b • Γ y.1 i.1 := by
    funext k; simp [part,packet]
  have v : part 1 (b • packet B η Γ y i) = fill (highField B η b y.1 y.2) i := by
    rw [← h,fill_scale]
    funext k; simp [part,packet]
  have w : part 2 (b • packet B η Γ y i) = b • Γ y.1 (step i.1 i.2) := by
    funext k; simp [part,packet]
  rw [product,u,v,w]
  rfl

variable (pΓ : Tendsto Γ (𝓝 0) (𝓝 0))
include pΓ
theorem packet_near (η : ℝ) :
    Tendsto (fun y => packet B η Γ y i) (𝓝 0) (𝓝 0) := by
  have f := (regular_fill (0:Space2 l M)).continuousAt.tendsto
  rw [fill_zero] at f
  have t := f.comp ((continuous_snd.tendsto _).comp (small_pair B 1 η))
  have u : Tendsto (fun y : Variables l M => Γ y.1) (𝓝 0) (𝓝 0) :=
    pΓ.comp (continuous_fst.tendsto _)
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [packet]
  split_ifs
  · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u _) _
  · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t _) _
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u _) _

theorem small_packet (η b : ℝ) :
    Tendsto (fun y => b • packet B η Γ y i) (𝓝 0) (𝓝 0) := by
  simpa using (packet_near B Γ i pΓ η).const_smul b

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
