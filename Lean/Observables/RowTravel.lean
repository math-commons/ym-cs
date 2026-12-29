import StepTransfer

/-!
# A single stationary transition acting on arbitrary local readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}


structure Travel (p : Setup l τ k) (V : Field M → AngleSlot N → ℝ)
    (a : Site N → Site M) (q : ℝ) : Prop where
  small : ∀ U, InPatch p U → ‖V U‖ ≤ p.c
  unit : V 1 = 0
  vacuum : ∀ U, InPatch p U → Equivalent 1 U → Equivalent 1 (view p V U)
  rows : ∀ c x i, LocalRead p (a x) q (angleEntry V c x i)

variable {a : Site N → Site M} {B : Field M → AngleSlot N → ℝ}

theorem Travel.pull (h : Travel p B a q) (r : q ≤ 1)
    (lips : ∀ x y, dist (locate (a x)) (locate (a y)) ≤ dist (locate x) (locate y))
    {f : Field N → ℂ} (u : LocalRead p y C f) :
    LocalRead p (a y) C (f ∘ view p B) := by
  obtain ⟨F,c,z⟩ := u
  choose X b e using h.rows
  let T : AngleSlot N → Series (AngleSlot M) := fun i => X i.2 i.1.1 i.1.2
  let π : Point N 1 → Point M 1 := fun x => locate (a x.get)
  let t := p.s₂.disk.data.pos.le
  let w := locate ∘ AnalyticHistory.tail (M:=M)
  have d : ∀ i : AngleSlot N, cost (RowSubstitution.w w t {π (locate i.1.1)}) (T i) ≤ 1 :=
    fun i => (b i.2 i.1.1 i.1.2).trans r
  refine ⟨subst F T,?_,?_⟩
  · have m := AbsoluteComposition.move w t (locate ∘ AnalyticHistory.tail) t {locate y} π F T
      (fun x y => mul_le_mul_of_nonneg_left (lips x.get y.get) t) d
    rw [Set.image_singleton] at m
    exact m.trans c
  intro u g v
  have j := h.small _ ⟨u,g,rfl⟩
  rw [Function.comp_apply,view,← z _ j (unit_box (j.trans (chart_small p).le))]
  apply AbsoluteComposition.eval w t Set.univ (π ∘ locate ∘ AnalyticHistory.tail) F T
    (fun _ => Set.mem_univ _) d
  intro i
  refine (e i.2 i.1.1 i.1.2 u g v).trans ?_
  rw [unitPoint,Occurrence.point]
  rfl

#print axioms Travel.pull

end YMCS.Marked.XJ.Match.Compatible.LocalLift
