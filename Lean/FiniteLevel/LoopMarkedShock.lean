import LoopMarkedRootDisk

/-!
# Original displacement edge relative to its stationary edge at any core field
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

open YMCS.RowSubstitution
variable (disk₀ : RootDisk E t b hγ L₀ V) {ρ : ℝ} (hp : 0 < ρ)
    (room : ρ * L₀ ≤ 1) (a : 2*σ ≤ γ)
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v)
    {J : Type} (p : J → Point (fine l M) 1)


def blockRow (i : Free l M) : Map (Free l M) where
  toFun X := Slice.offset B 1 X i
  map_add' X Y := by simp [Slice.offset]
  map_smul' c X := by simp [Slice.offset]

def velocity (e : Site (fine l M) × Axis) : Map (Free l M) :=
  if h : Slice.marked l M e then 0 else blockRow B ⟨e,h⟩

def shock (ε : ℝ) (X : Modes l M) : Field (fine l M) :=
  displaced B ε X * (E.center (expPoint t v))⁻¹

lemma shock_value (e : Site (fine l M) × Axis) (X : Modes l M) :
    shock B ε X e = Colour.move (ε • velocity B e X) := by
  rw [shock,Pi.mul_apply,Pi.inv_apply,displaced,displace,velocity]
  split
  · simp [Colour.move_zero]
  simp [blockRow,Slice.offset]

lemma shock_zero : shock B ε 0 = 1 := by
  funext e
  simp [shock_value,Colour.move_zero]

lemma shock_mul (X : Modes l M) : shock B ε X * E.center (expPoint t v) = displaced B ε X := by
  simp [shock]

lemma shock_cont : Continuous (shock B ε) := by
  apply continuous_pi
  intro e
  simp_rw [shock_value]
  exact Angular.cont_move.comp ((velocity B e).continuous_of_finiteDimensional.const_smul ε)

def kickPoint (s : Scale l m H) (ρ ε : ℝ) (X : Modes l M) :
    AngleSlot (fine l M) → ℝ :=
  fun i => ρ * (ε/scaleHigh s) * velocity B i.1 X i.2

lemma kick_exp (s : Scale l m H) (X : Modes l M) (p₀ : 0 < ρ) :
    expPoint (rawRadius s ρ) (kickPoint B s ρ ε X) = shock B ε X := by
  have p₁ := positive_high s
  funext e
  rw [shock_value]
  change Colour.move (WithLp.toLp 2
    (fun i => rawRadius s ρ / 2 * kickPoint B s ρ ε X (e,i))) = _
  congr 1
  ext i
  change rawRadius s ρ / 2 * (ρ * (ε/scaleHigh s) * velocity B e X i) =
    ε * velocity B e X i
  rw [rawRadius]
  field_simp

#print axioms shock_value
#print axioms shock_zero
#print axioms shock_mul
#print axioms shock_cont
#print axioms kick_exp
end YMCS.Torus.WilsonLoop.Marked.Ball
