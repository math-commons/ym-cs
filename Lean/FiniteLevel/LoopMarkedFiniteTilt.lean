import LoopMarkedTiltValue

/-!
# Finite scalar log-tilt estimate at a closed word in the signed physical law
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

def price (s : Scale l m H) (hσ : 0 ≤ σ) (o : Site (fine l M))
    (F : Series (AngleSlot (fine l M))) (L : JointLift l M) :=
  2*Real.exp 8*cost (joint (TwoFields.corners l M) hσ o) (subst F L) / quota s

include mv W hrd hb f rt ok

theorem finite_tilt (first : ExactFirst s E t b ε δ G O)
    (z : ℝ) (hz : |z| * price s hσ o F L ≤ 1) :
    let D := biased s P E t G ε δ 0 W
    partition (δ/ε) D ≠ 0 ∧ transfer (δ/ε) D (delta W C ε) z ≠ 0 ∧
    ‖logTilt (δ/ε) D (delta W C ε) z - z * quadratic W C ε δ‖ ≤
      |z| * (price s hσ o F L * (High.expense δ 4 * ε^4)) := by
  let p := TwoFields.corners l M
  have e : 2*Real.exp 8*cost (joint p hσ o) (z • subst F L) / quota s =
      |z| * price s hσ o F L := by
    unfold price
    rw [scaleCost]
    unfold p
    ring
  obtain ⟨Y,h,k⟩ := cross_reserved p (Function.Embedding.refl _) (fun _ => rfl)
    rt hσ P q (z • subst F L) o first ok (e.trans_le hz)
  rw [e,mul_assoc] at h
  have u : disk (0:AngleSlot M → ℂ) := by intro i; simp
  obtain ⟨nz,nz₁,read⟩ := k 0 u 0 (by simpa using hb.le) (by intro; simp) W
  rw [scaled_twist W first.source hrd hb f] at nz₁ read
  have eq : (0:AngleSlot M → ℂ) ∘ (Function.Embedding.refl _) = 0 := rfl
  rw [eq,scaled_quadratic mv W first.source hrd hb f P O] at read
  refine ⟨nz,nz₁,?_⟩
  rw [logTilt,← read,add_sub_cancel_left]
  exact (contract (character 0 u) Y).trans ((boundNorm _ _).trans h)

#print axioms finite_tilt
end YMCS.Torus.WilsonLoop.Marked.Ball

