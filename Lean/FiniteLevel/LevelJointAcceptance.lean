import LevelJointBill
/-!
# Lower and upper bounds on the total accepted variation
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

namespace Joint
open Metric ZeroFree
variable {R B v θ price : ℝ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m b₀ : X → ℝ}
variable {m₀ : Field M → ℝ} {φ : Field M → Field (fine l M) → ℝ}
variable {δ p w r₀ ρ₁ : ℝ} {d : ℕ} {U₁ : Field (fine l M)}
variable {I₁ : Laws (fine l M)} {ψ : Field (fine l M) → ℝ} {a₀ b₁ : ℝ}
lemma integral_form (W : Comparison.Window l M) (I : Laws (fine l M)) (s t : ℝ) :
    admitted W s t I =
      ∫ z in event W s, ‖I.a z.1‖ ∂(prior (fine l M)).prod (law M t) := by
  rw [admitted,← integral_indicator (event_meas _ _)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    by_cases h₀ : z ∈ event W s <;> simp [Guard.base,h₀])

theorem upper (W : Comparison.Window l M) (I : Laws (fine l M)) (s t : ℝ) :
    admitted W s t I ≤ I.mass := by
  rw [integral_form]
  refine (setIntegral_le_integral (I.ia.norm.comp_fst (law M t))
    (ae_of_all _ fun _ => norm_nonneg _)).trans_eq ?_
  rw [integral_fun_fst (f:=fun U => ‖I.a U‖),probReal_univ,one_smul]
  rfl

theorem half_admitted (guards : Guards W₀ a s r)
    (rare : (law M t).real (failure M r) ≤ 1/2) (I : Laws (fine l M)) :
    (∫ U in Noise.region (fine l M) r, ‖I.a U‖ ∂prior (fine l M)) * (1/2) ≤
      admitted W₀ s t I := by
  obtain ⟨f₀,reg,small,_,_,active⟩ := guards
  have sub : (Noise.region (fine l M) r ×ˢ f₀.failᶜ) ⊆ event W₀ s := by
    rintro ⟨U,Z⟩ ⟨hU,hZ⟩
    rw [← active]
    exact f₀.forward U (small.symm ▸ hU) Z hZ
  have pc : 1/2 ≤ (law M t).real f₀.failᶜ := by
    rw [measureReal_compl reg.bad]
    have m := (measureReal_mono reg.spike).trans rare
    simp only [probReal_univ]
    linarith
  rw [integral_form]
  refine le_trans ?_ (setIntegral_mono_set (I.ia.norm.comp_fst (law M t)).integrableOn
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall sub))
  have e := setIntegral_prod_mul (μ:=prior (fine l M)) (ν:=law M t)
    (fun U => ‖I.a U‖) (fun _ => (1:ℝ)) (Noise.region (fine l M) r) f₀.failᶜ
  simp only [mul_one,setIntegral_const,smul_eq_mul] at e
  refine le_trans ?_ (le_of_eq e.symm)
  exact mul_le_mul_of_nonneg_left pc (integral_nonneg fun _ => norm_nonneg _)

#print axioms upper
#print axioms half_admitted

end Joint

end YMCS.Level.PureGuard
