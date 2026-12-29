import LoopMarkedAdvance
/-!
# Composing any centered local matrix entry with a small angular row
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
open LatticePaths ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
open scoped YMCS.AbsoluteSeries
variable {N N' : Shape} {γ μ : ℝ}
    {Y : Type} [PseudoMetricSpace Y] [Finite Y] (p : AngleSlot N → Y)
    (hr : 0 ≤ μ) (o : Y) (g : 0 ≤ γ)
    (x₀ : Site N') (d : Dir) (a c : Color)

lemma no_base [Fintype J] {F : Series J} (h : ev 0 F = 0) : cut Set.univ F = 0 := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  change ev (rc x) _ = ev (rc x) _
  rw [ev_cut,show mask Set.univ (rc x) = 0 by funext i; simp [mask],
    h,ev_eq _ (rc_unit hx),map_zero]

include g in
theorem local_price [Fintype J] {F : Series J} (h : ev 0 F = 0)
    (S : J → Series (AngleSlot N))
    (u : ∀ j, cost (w p hr {o}) (S j) ≤ 1)
    (c : ∀ j, cost (w p hr {o}) (S j) ≤ γ) :
    cost (w p hr {o}) (subst F S) ≤ ‖F‖ * γ := by
  have v := Discount.cost_subst p hr (fun _ : J => ()) le_rfl {()}
    (fun _ => o) F S Set.univ (by intro _ _; simp) u (fun j _ => c j) (no_base h) g
  rw [Set.image_singleton,YMCS.ImplicitRows.flat] at v
  exact v

def edge (x : Site N) (d : Dir) : Site N × Axis :=
  (if d.2 then x - Pi.single d.1 1 else x,d.1)

def bond (x : Site N) (d : Dir) : Leg N := ⟨x,[d]⟩

lemma same_bond (u v : AngleSlot N' → ℝ) (h : ∀ j, u (edge x₀ d,j) = v (edge x₀ d,j)) :
    (bond x₀ d).hol (expPoint t u) = (bond x₀ d).hol (expPoint t v) := by
  have e : expPoint t u (edge x₀ d) = expPoint t v (edge x₀ d) := by
    have k : atField (t/2) u (edge x₀ d) = atField (t/2) v (edge x₀ d) :=
      funext fun j => congrArg ((t/2)*·) (h j)
    simp [expPoint,linksOf,k]
  obtain ⟨i,b⟩ := d
  cases b <;> simp [bond,Leg.hol,Links.along,links,edge] at e ⊢ <;> exact e

lemma bond_off :
    ev 0 ((bond x₀ d).minus t a c) = 0 := by
  have e := (bond x₀ d).minus_read t a c 0 (by simp) (by intro; simp)
  rw [exp_zero,Leg.element_unit] at e
  rw [← rc_zero]
  exact e

#print axioms no_base
#print axioms local_price
#print axioms same_bond
#print axioms bond_off
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

