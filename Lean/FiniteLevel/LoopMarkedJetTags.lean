import LoopMarkedJetRay
import LoopMarkedJetFormula
/-!
# Constant low angles and individual tags in the fixed representative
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
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {N : Shape}

abbrev Var (N : Shape) (n : ℕ) := AngleSlot N ⊕ Fin n

def point (N : Shape) (α : Fin n → ℂ) : Var N n → ℂ := Sum.elim 0 α

def labels (N : Shape) : Fin n → Set (Var N n) := tagSet (AngleSlot N) (fun i => {i})

def Represents (t b : ℝ) (F : Fin n → Series (Var N n))
    (ψ : Fin n → Field N → ℂ) : Prop :=
  ∀ y : AngleSlot N → ℝ, ‖y‖ ≤ b → ∀ α : Fin n → ℂ, disk α → ∀ i,
    ev (Sum.elim (rc y) α) (F i) = α i * ψ i (expPoint t y)

lemma point_disk (N : Shape) {α : Fin n → ℂ} (ha : disk α) : disk (point N α) := by
  rintro (i|i)
  · simp [point]
  exact ha i

lemma ones (n : ℕ) : disk (1 : Fin n → ℂ) := by intro; simp

lemma mask_point (i : Fin n) (α : Fin n → ℂ) :
    mask (labels N i) (point N α) = point N (fun j => if j = i then 0 else α j) := by
  funext j
  cases j <;> simp [labels,tagSet,mask,point]

lemma hide_disk {α : Fin n → ℂ} (ha : disk α) (i : Fin n) :
    disk (fun j => if j = i then 0 else α j) := by
  intro j
  dsimp only
  split
  · simp
  exact ha j

include row src hb in
theorem measured (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε))
    (α : Fin n → ℂ) :
    ∃ y : AngleSlot (fine l M) → ℝ, ‖y‖ ≤ b ∧ expPoint t y = displaced W ε X ∧
      rowAt (tagged L (Fin n)) (highArgument (scaleHigh s) ε X) (point M α) =
        Sum.elim (rc y) α := by
  obtain ⟨y,f,k,u⟩ := row.identity W X h hb.le
  refine ⟨y,f,k,?_⟩
  funext j
  rcases j with j|j
  · rw [tagged_low]
    have z : Propagation.Box (physicalRow s ε X 0) := by
      rintro (i|i)
      · exact high_unit src.source X h i
      simp [physicalRow]
    have d : TwoFields.combined (highArgument (scaleHigh s) ε X) (point M α ∘ Sum.inl) =
        rc (physicalRow s ε X 0) := by
      funext i
      cases i <;> simp [rc,physicalRow,point,TwoFields.combined]
    rw [rowAt,d]
    exact u z j
  exact tagged_ext _ _ _ _

variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)

include src row hb ha rep in
lemma read (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) (i : Fin n) :
    ev (rowAt (tagged L (Fin n)) (highArgument (scaleHigh s) ε X) (point M α)) (F i) =
      α i * ψ i (displaced W ε X) := by
  obtain ⟨y,r,f,u⟩ := measured src row hb W X h α
  rw [u,rep y r α ha i,f]

include src row hb ha rep in
theorem change_tag (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) (i : Fin n) :
    increment (tagged L (Fin n)) (highArgument (scaleHigh s) ε X) (point M α) (F i) =
      α i * (ψ i (displaced W ε X) - ψ i 1) := by
  have z : (0:Modes l M) ∈ Gibbs.box (Free l M) (δ/ε) := by
    rw [box_balls]
    intro j
    simpa using (radius_positive src).le
  have f := read src row hb W rep ha 0 z i
  have u : highArgument (scaleHigh s) ε (0:Modes l M) = 0 := by ext; simp [highArgument]
  have y : displaced W ε 0 = 1 := by
    funext j
    rw [link_value,map_zero,smul_zero,Colour.move_zero]
    rfl
  rw [u,y] at f
  rw [increment,read src row hb W rep ha X h i,f,mul_sub]

#print axioms point_disk
#print axioms ones
#print axioms mask_point
#print axioms hide_disk
#print axioms measured
#print axioms read
#print axioms change_tag
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
