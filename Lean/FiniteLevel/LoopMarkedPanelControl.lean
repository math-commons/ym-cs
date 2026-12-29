import LoopMarkedPanelContacts
/-!
# Reducing a normalized operator estimate to cleared leading models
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

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U : Finset (Fin m)) (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)
open NormedSpace
variable (V : Finset (Fin m))
variable {d : ℕ+} {B : ℝ}

theorem cut_exp (A : Set (Fin m)) : cut A (exp F) = exp (cut A F) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  have k := rc_unit hx
  have y : ∀ p : Fin m → ℂ, disk p → ∀ R : Series (Fin m),
      ev p (exp R) = Complex.exp (ev p R) := by
    intro p q R
    exact exponential (character p q) R
  change ev (rc x) _ = ev (rc x) _
  rw [ev_cut, y _ (mask_disk A k),y _ k,ev_cut]

def cleared (d : ℕ+) (B : ℝ) : Prop :=
  ∀ U : Finset (Fin m),
    ‖decode p (factor d) e (Ink.test e U D) (exp (cut (banned e U) F))‖ ≤
      (d.val:ℝ)^U.card * B

theorem cleared.contacts (h : cleared p e D F d B) :
    contactBound p (factor d) e D (exp F) B := by
  intro U
  apply priced_pin p e U D (exp F) B
  rw [cut_exp]
  exact h U

theorem cleared.control (h : cleared p e D F d B) (b : 0 ≤ B) (G : Series (Fin m)) :
    ‖decode p (factor d) e D (exp F * G)‖ ≤ B * ‖G‖ :=
  contact_all _ _ _ _ G _ b (h.contacts p e D F)

#print axioms cut_exp
#print axioms cleared.contacts
#print axioms cleared.control
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

