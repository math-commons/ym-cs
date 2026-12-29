import LoopMarkedSpectral

/-!
# A single analytic inverse square root reads the physical Hessian on the closed real chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {γ L₀ : ℝ} {hγ : 0 ≤ γ} {V : SeriesMat l M}

structure RootDisk (E : Branch l M β τ A) (t b : ℝ) (hγ : 0 ≤ γ) (L₀ : ℝ)
    (V : SeriesMat l M) : Prop where
  gate : Gate t
  room : b < 1
  rows : KernelRows.Rows (geo l M hγ) V L₀
  exact_root : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b →
    ∀ hu : Propagation.Box (enter t u), ∀ B : CoreForm E t u,
      Jacobian.read (unitPoint _ hu) V = mat (HighForm.root B.symm)

variable (disk₀ : RootDisk E t b hγ L₀ V)
include disk₀ in
lemma RootDisk.real (u : AngleSlot M → ℝ) (hu : ‖u‖ ≤ b) : Propagation.Box (enter t u) :=
  unit_box ((disk₀.gate.inside (hu.trans disk₀.room.le)).trans (hu.trans disk₀.room.le))

include mv in
theorem root_disk :
    ∃ γ L₀, ∃ hγ : 0 ≤ γ, ∃ V : SeriesMat l M, RootDisk E t b hγ L₀ V := by
  obtain ⟨_,_,_,_,_,_,_,γ,hγ,_,Z,U,_,_,_,Λ₀,ξ,ζ,pr,core,gate,cover,margin,_,_,
    spec,pos,_⟩ := mv.data
  obtain ⟨V₁,k,z⟩ := retained_chart spec pos
  exact ⟨γ,(Real.sqrt Λ₀)⁻¹ * diskCost ξ ζ,hγ,V₁,gate,margin.trans cover.2.1,k,
    fun _ hu a B => root_readback gate cover core (hu.trans_lt margin) pr spec z a B⟩

include disk₀ in
lemma RootDisk.nonnegative : 0 ≤ L₀ := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Free l M) by
    rw [free_count]
    positivity)
  exact (sum_nonneg (fun j _ => SpatialCost.nonneg _ _)).trans (disk₀.rows (i,0))

#print axioms RootDisk.real
#print axioms root_disk
#print axioms RootDisk.nonnegative
end YMCS.Torus.WilsonLoop.Marked.Ball
