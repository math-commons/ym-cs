import DiskTuning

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
variable (cap : Reference P L D h R D₀ δ) (f : LocalScore H P)
    (small : R*ρ ≤ δ/2) (d : LocalData B (adjusted P L ρ) G t η)
    (a : 0 < η) (ht : 0 < t) (v : Describes t β A G)
    (g : Moment (anchor l M) (inverse H) r D)

variable {X Z : Displacement l M}
    (v₁ : Carries h K ρ t β A G)
    (st : ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G)
       X Z h (3*R) D₀ K ρ)
    (hl : 2 ≤ l.val)
    (ch : Chosen l τ h D K R D₀ ρ m Λ D₁ E q)
    (j₀ : AtCenter H B (adjusted P L ρ) G t η X h (3*R) ρ)
    (lt : t ≤ ρ)

structure Certified (h : 0 < r) (D R D₀ ρ t m Λ D₁ E q η : ℝ)
    (Y : Displacement l M) (S : SeriesMat l M) : Prop where
  scale : Window l r D D₀ R η
  point : ReadsCenter B t Y
  price : Rows loc (rawMark l M) h.le (sizeAt l r D R E t) Y
  raw : Represents B H t S
  changeCost : KernelRows.Rows (geo l M h.le) (change H Y S)
    (perturb (3*D₁) (sizeAt l r D R E t) (2*(3*R*ρ)))
  spectrum : Spectral B t m Λ (volumeCost l r) (ratioAt q) h.le (movingForm H Y S)

include old e cap f small d a ht g v₁ st hl ch j₀ lt in
theorem actual_disk :
    Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X)
      (scoreMatrix (forceAt (adjusted P L ρ) G H) X) := by
  have z := ch.ready
  have s := z.positive
  obtain ⟨u,w,b,k⟩ := ch.vacua old B H
  have y := bounded_scale B h P G L H old s e cap f small d ht v₁.1 g
  have a₀ := actual_center B h P G L H old e cap f small d a ht g v₁ st hl z
  have b₀ := center_price B h P G L H a ht st z y b
  have c₀ := actual_metric B h P G L H old s e cap f small d a ht v₁.1 j₀
  have n := ch.derivative
  have p₁ : 0 ≤ E+upper l r D R/8 := by unfold upper; positivity
  have y₁ : 0 ≤ sizeAt l r D R E t := mul_nonneg ht.le p₁
  have c₁ : 0 ≤ sizeAt l r D R E ρ := mul_nonneg s.le p₁
  have q₁ : 0 ≤ 2*(3*R*ρ) := by have := z.base; positivity
  have v₂ : 0 ≤ volumeCost l r := mul_nonneg (by norm_num) (shell_pos _ h).le
  have j := j₀.2.matrix
  have v₃ : 0 ≤ ratioAt q := by unfold ratioAt; have := ch.lo; positivity
  refine ⟨y,a₀,b₀,c₀,cost_bound H h.le _ _ (by have := ch.price; positivity) y₁ q₁
    (vacuum_price h.le H.op w) b₀ j,?_⟩
  refine spectral h.le B ch.lower ch.top (form_read B _ H old u c₀ a₀) v₂ v₃
    (by unfold ratioAt; linarith [ch.hi]) ?_
  exact power_change H h.le _ _ ch.price c₁ q₁ ch.top w
    (fun i => (b₀ i).trans (mul_le_mul_of_nonneg_right lt p₁)) j v₂ ch.lo k ch.room

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
