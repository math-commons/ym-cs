import LoopMarkedKernelPush
/-!
# Contract an arbitrary finite family before applying the gauge-invariance test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {R K T : Series (Var (fine l M) n)} {Z Y : Series (Var M n)}
    (C : Fin n → Chart (fine l M) t b) (a c : Fin n → Color)
variable {s₀ : Scale l m H}
  {R₀ K₀ : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Vacuum.Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀)
  {G₁ : Field (fine l M) → ℂ} {F : Series (Fin n) →L[ℝ] ℂ}
variable {I : Type} [Fintype I] {Φ : I → Series (Fin n) →L[ℝ] ℂ}
    {T₀ : I → Series (Var (fine l M) n)} {Y₀ : I → Series (Var M n)}
    (push : ∀ i, Push s E t b ε δ G L (T₀ i) (Y₀ i)) (lin : ∀ i, Respects (Φ i))

def contractAt {N : Shape} (Φ : I → Series (Fin n) →L[ℝ] ℂ)
    (T : I → Series (Var N n)) (x : AngleSlot N → ℂ) :=
  ∑ i, Φ i (seriesAt (T i) x)

def RepresentsDensity {N : Shape} (t b : ℝ) (G G₁ : Field N → ℂ)
    (Φ : I → Series (Fin n) →L[ℝ] ℂ) (T : I → Series (Var N n)) : Prop :=
  Slice.Admitted G ∧ Slice.Admitted G₁ ∧ ∀ v : AngleSlot N → ℝ, ‖v‖ ≤ b →
    G₁ (expPoint t v) = G (expPoint t v) * contractAt Φ T (rc v)

include push lin in
theorem contract_mean {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v) :
    contractAt Φ Y₀ (rc v) = ∫ X, chartLaw v B G ε δ X *
      contractAt Φ T₀ (angleAt L v s ε X) ∂cubeLaw l M ε δ := by
  have r i : Integrable (fun X => chartLaw v B G ε δ X *
      Φ i (seriesAt (T₀ i) (angleAt L v s ε X))) (cubeLaw l M ε δ) := by
    have e := (Φ i).integrable_comp (push i v hv B).2.1
    simp only [show ∀ z R, Φ i (weigh z R) = z*Φ i R from lin i] at e
    exact e
  unfold contractAt
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum univ (fun i _ => r i)]
  exact sum_congr rfl (fun i _ => (push i).linear (Φ i) (lin i) hv B)

variable (z : RepresentsDensity t b G G₁ Φ T₀)
include z row in
theorem RepresentsDensity.packet {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b)
    (B : CoreForm E t v) (X : Modes l M) (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    signedPacket B G₁ ε (δ/ε) X =
    signedPacket B G ε (δ/ε) X * contractAt Φ T₀ (angleAt L v s ε X) := by
  obtain ⟨y,hy,⟨g,p⟩,r⟩ := angular_orbit L v B row.reads hv X hX
  have e := z.2.2 y hy
  rw [p,z.1.inv,z.2.1.inv] at e
  rw [r]
  unfold signedPacket ratioWeight
  dsimp only
  rw [e]
  ring

#print axioms contract_mean
#print axioms RepresentsDensity.packet
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

