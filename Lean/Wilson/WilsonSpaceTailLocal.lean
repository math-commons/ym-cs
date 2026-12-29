import WilsonSpaceTailQuiet
/-!
# Equivalence of physical near-origin regularity and momentum tightness
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {P : ∀ i, Plane.Base (N i) → ℂ} (v : BoundedPower P)


lemma axes_chart (N : Shape) (m n : ℤ) :
    chart N (offset N m n) =
      ((((m:ℝ) / (N 0).val:ℝ):UnitAddCircle),(((n:ℝ) / (N 1).val:ℝ):UnitAddCircle)) := by
  simp [offset,chart,ZMod.toAddCircle_intCast]

include v

theorem quiet_limit (h : Quiet N P) {f : ℕ → ℕ} (b : Tendsto f atTop atTop)
    {x : ∀ i, Plane.Base (N (f i))} (e : Tendsto (fun i => chart _ (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => loss (P (f i)) (x i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨V,d,l⟩ := h _ (half_pos p)
  filter_upwards [b.eventually v.pos,b.eventually l,e.eventually d] with i a j y
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (loss_bounds a _).1]
  exact (j _ y).trans_lt (half_lt_self p)

theorem quiet_iff : Quiet N P ↔ spatialTight N P := by
  refine ⟨?_,tight_quiet v⟩
  intro h
  have c : Tendsto (fun x:ℝ => (x:UnitAddCircle)) (𝓝 0) (𝓝 0) := by
    simpa only [AddCircle.coe_zero] using
      (show Continuous (fun x:ℝ => (x:UnitAddCircle)) from AddCircle.continuous_mk' _).continuousAt (x:=0) |>.tendsto
  constructor
  · apply (invisible_iff v (fun i => Nat.cast_pos.mpr (N i 0).pos)).mp
    intro f b m g
    refine quiet_limit v h b ?_
    simp_rw [step_x _ _,axes_chart]
    simp only [Int.cast_zero,zero_div,AddCircle.coe_zero]
    exact
      (c.comp g).prodMk_nhds (tendsto_const_nhds (x:=(0:UnitAddCircle)))
  apply (invisible_iff v (fun i => Nat.cast_pos.mpr (N i 1).pos)).mp
  intro f b m g
  refine quiet_limit v h b ?_
  simp_rw [step_y _ _,axes_chart]
  simp only [Int.cast_zero,zero_div,AddCircle.coe_zero]
  exact
    (tendsto_const_nhds (x:=(0:UnitAddCircle))).prodMk_nhds (c.comp g)

#print axioms axes_chart
#print axioms quiet_limit
#print axioms quiet_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
