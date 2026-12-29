import LoopMarkedJetPiece

/-!
# The incident quadratic jet in a family of independent slot amplitudes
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
variable (U : Fin n → TwoFields.Mixed l M J) {x₁ : J → ℂ} (hx₁ : disk x₁)
  (i : Fin n) (α : Fin n → ℂ)
  (V : Fin n → TwoFields.Mixed l M J) (R : TwoFields.Mixed l M J)

def single (s : Scale l m H) (ε δ : ℝ) (x₁ : J → ℂ)
    (O : First l M) (i : Fin n) :=
  ∫ X, piece s ε x₁ (U i) 2 X + O 0 X * piece s ε x₁ (U i) 1 X
    ∂product (Free l M) (δ/ε)

def coupling (s : Scale l m H) (ε δ : ℝ) (x₁ : J → ℂ) (i j : Fin n) :=
  ∫ X, piece s ε x₁ (U i) 1 X * piece s ε x₁ (U j) 1 X ∂product (Free l M) (δ/ε)

def jet (c : Fin n → ℂ) (q : Fin n → Fin n → ℂ) (i : Fin n) (α : Fin n → ℂ) :=
  α i * c i + (α i ^ 2 / 2) * q i i +
    ∑ j ∈ univ.erase i, (α i * α j) * q i j

include src hx₁ in
theorem jet_polynomial
    (h : ∀ X ∈ Gibbs.box (Free l M) (δ/ε), ∀ d : ℕ,
      piece s ε x R d X = α i * piece s ε x₁ (U i) d X)
    (k : ∀ X ∈ Gibbs.box (Free l M) (δ/ε), pieces s V ε x 1 X =
      ∑ j ∈ univ.erase i, α j * piece s ε x₁ (U j) 1 X) :
    approx V R s ε δ x (O 0) =
      jet (single U s ε δ x₁ O) (coupling U s ε δ x₁) i α := by
  let Z := fun j => piece s ε x₁ (U j) 1
  let B := piece s ε x₁ (U i) 2
  let ν := product (Free l M) (δ/ε)
  let D := fun X => α i * (B X + O 0 X * Z i X)
  let R₀ := fun X => (α i ^ 2 / 2) * (Z i X * Z i X)
  let R₁ := fun j X => (α i * α j) * (Z i X * Z j X)
  have ok (j : Fin n) := box_integral (radius_positive src)
    ((piece_cont src hx₁ (U i) 1).mul (piece_cont src hx₁ (U j) 1))
  have hD : Integrable D ν := ((box_integral (radius_positive src) (piece_cont src hx₁ (U i) 2)).add
    (first_piece_integral src hx₁ (U i) 1)).const_mul (α i)
  have h₀ : Integrable R₀ ν := (ok i).const_mul _
  have h₁ (j : Fin n) (_ : j ∈ univ.erase i) : Integrable (R₁ j) ν := (ok j).const_mul _
  calc
    _ = ∫ X, D X + R₀ X + ∑ j ∈ univ.erase i, R₁ j X ∂ν := by
      apply integral_congr_ae
      have t := YMCS.Gibbs.cube (I:=Free l M) (volume : Measure T) (radius_positive src)
      filter_upwards [t.full] with X g
      simp only [D,B,Z,R₀,R₁,h X g,k X g,add_mul,sum_mul]
      rw [show ∑ j ∈ univ.erase i, α j * piece s ε x₁ (U j) 1 X *
        (α i * piece s ε x₁ (U i) 1 X) = ∑ j ∈ univ.erase i,
        α i * α j * (piece s ε x₁ (U i) 1 X * piece s ε x₁ (U j) 1 X)
        from sum_congr rfl (fun _ _ => by ring)]
      ring
    _ = _ := by
      rw [integral_add (show Integrable (fun X => D X + R₀ X) ν from hD.add h₀) (integrable_finsetSum _ h₁),integral_add hD h₀,
        integral_finsetSum _ h₁]
      simp only [D,R₀,R₁,integral_const_mul]
      rfl

#print axioms jet_polynomial
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
