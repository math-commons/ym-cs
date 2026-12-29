import LevelTentTotal
/-!
# One-sided physical growth derived from the real chart and local overlaps
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
def LocalCorrection (ht : 0 < t) (J ρ h β : ℝ) (k : ℕ) (I : Laws M)
    (F : Field M → ℝ) :=
  ∃ (H : Dens M) (c : ℝ), pays ht.le (J*k) H ∧ (∀ x, Agrees (H x) ρ J) ∧
    ∀ u : Space M, ‖u‖ ≤ h →
      ‖I.a (lift u)‖ = exp (c + (chartSum ρ H u).re - β * normalizedAction β F (lift u))

lemma LocalCorrection.real (part : LocalCorrection ht J ρ h β k I F) :
    Correction ht J ρ h β k I F := by
  obtain ⟨H,c,p₀,_,y⟩ := part
  exact ⟨H,c,p₀,y⟩

theorem LocalCorrection.growth
    (part : LocalCorrection ht J ρ h β k I (candidate i P.t β A G))
    (old : P.Has i M β C A G) (inv : Slice.Admitted I.a) (room : Interior P a h)
    (hJ : 0 ≤ J) (hy : 0 < ρ) (inside : h ≤ ρ) (z₀ : Radius ρ h r)
    (wide : ∀ j, 4*n ≤ (M j).val) (period : k*exp (-(t*n)) ≤ 1)
    (enough : localPrice ρ J t ≤ b) (cover : Noise.region M s ⊆ tube M h) :
    Growth (actionAt P i β A G) s β I k b b := by
  obtain ⟨H,c,p₀,ag,y⟩ := part
  let D := actionAt P i β A G
  have read (U : Field M) (g : Frames M) (v : Space M) (hv : ‖v‖ ≤ h)
      (e : lift v = rotate g U) :
      remainderAt β I D U = c + (chartSum ρ H v).re := by
    have d₀ : normalizedAction β (candidate i P.t β A G) (lift v) = D U := by
      unfold D
      rw [e,actionAt,read_orbit (g:=g) (fixed_pairs P.core old)
        (by rw [← e]; exact small_mono (room.core hv) (half_le_self P.core.pos.le))]
    have b₁ := y v hv
    rw [d₀,e,inv.inv] at b₁
    unfold remainderAt
    rw [b₁,Real.log_exp,sub_add_cancel]
  intro U e
  obtain ⟨g,v,hv,eq⟩ := cover e
  change remainderAt β I D U - remainderAt β I D 1 ≤ _
  rw [read U g v hv eq,read 1 1 0 (by simpa using room.pos.le) (by rw [lift_zero,neutral]),
    add_sub_add_left_eq_sub]
  have x₁ := aggregate (lift v) ht hJ z₀.pos z₀.high hy period enough
  have symm : energy (lift v) = energy U := by rw [eq,energy_rotated]
  rw [symm] at x₁
  exact (rows (ht:=ht) ag p₀ hy inside z₀ wide hv).trans x₁

#print axioms LocalCorrection.real
#print axioms LocalCorrection.growth

end Tent

end YMCS.Level.PureGuard
