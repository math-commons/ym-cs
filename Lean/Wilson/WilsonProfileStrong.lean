import WilsonStepKernel
/-!
# Strong L1 convergence up to contact for any one of the common refinements
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

variable {G : ℝ → ℝ} (p : Ready θ S v f) (k₀ : Represents S v f G) [NeBot f]


include p k₀ in
lemma Represents.dominated (h : t ∈ Set.Ioo (0:ℝ) 1) : |G t| ≤ envelope θ t := by
  have k := (k₀ _ h _ (p.samples t)).abs
  exact le_of_tendsto k (p.cool.mono fun _ c => c.dominate h)

include p k₀ in
theorem Represents.integrable (lt : θ < 1) :
    IntegrableOn G (Set.Ioo 0 1) := by
  apply (integrable_envelope lt).mono' ((k₀.continuous p).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
  rw [Real.norm_eq_abs]
  exact k₀.dominated p h

include p k₀ in
theorem Represents.strong [f.IsCountablyGenerated] (lt : θ < 1) :
    Tendsto (fun i => ∫ t in Set.Ioo (0:ℝ) 1, |staircase (S i) (v i) t - G t|)
      f (𝓝 0) := by
  have m := (k₀.continuous p).aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  have r := integrable_envelope lt
  conv_rhs => rw [← integral_zero (μ:=volume.restrict (Set.Ioo (0:ℝ) 1)) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (l:=f)
    (F:=fun i t => |staircase (S i) (v i) t - G t|) (f:=fun _ => (0:ℝ))
    (fun t => envelope θ t + envelope θ t) (Eventually.of_forall (fun i => ?_)) ?_
    (r.add r) ?_
  · have z := ((measurable_staircase (S i) (v i)).aestronglyMeasurable.sub m).norm
    simp only [Real.norm_eq_abs, Pi.sub_apply] at z
    exact z
  · filter_upwards [p.cool] with i c
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (c.dominate h) (k₀.dominated p h))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
  have z := ((k₀ _ h _ (p.samples t)).sub_const (G t)).abs
  rw [sub_self,abs_zero] at z
  exact z

#print axioms Represents.dominated
#print axioms Represents.integrable
#print axioms Represents.strong
end YMCS.Torus.WilsonLoop.Profile
