import GibbsWindow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X}
    {f h g : X → ℝ}

def line {X : Type} (f g : X → ℝ) (u : ℝ) (x : X) := f x + u*g x

def cov {X : Type} [MeasurableSpace X] (ν : Measure X) (f h g : X → ℝ) :=
  avg ν f (fun x => h x*g x) - avg ν f h * avg ν f g

namespace Window
variable (w : Window ν S)
include w

theorem numerator (c : Continuous f) (d : Continuous g) (e : Continuous h) (u : ℝ) :
    HasDerivAt (fun t => ∫ x, h x * exp (line f g t x) ∂ν)
      (∫ x, h x * g x * exp (line f g u x) ∂ν) u := by
  let F (t : ℝ) (x : X) := h x * exp (line f g t x)
  let G (t : ℝ) (x : X) := h x * g x * exp (line f g t x)
  have cc : Continuous G.uncurry := by unfold Function.uncurry G line; fun_prop
  obtain ⟨B,b⟩ := ((isCompact_closedBall u 1).prod w.compact).bddAbove_image cc.norm.continuousOn
  have a (x : X) (t : ℝ) : HasDerivAt (fun s => F s x) (G t x) t := by
    have p := ((((hasDerivAt_id' t).mul_const (g x)).const_add (f x)).exp).const_mul (h x)
    unfold F G line
    convert p using 1 <;> first | rfl | ring
  have cf (t : ℝ) : Continuous (F t) := by unfold F line; fun_prop
  have cg : Continuous (G u) := by unfold G line; fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => B) (ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable) (w.int (cf u))
    cg.aestronglyMeasurable
    (w.full.mono fun x hx t ht => b (Set.mem_image_of_mem _ (Set.mk_mem_prod
      (ball_subset_closedBall ht) hx)))
    (integrable_const B) (Eventually.of_forall fun x t _ => a x t)).2

theorem partition (c : Continuous f) (d : Continuous g) (u : ℝ) :
    HasDerivAt (fun t => part ν (line f g t))
      (∫ x, g x * exp (line f g u x) ∂ν) u := by
  simpa only [part,one_mul] using w.numerator c d (continuous_const (y := (1:ℝ))) u

theorem response (c : Continuous f) (d : Continuous g) (e : Continuous h) (u : ℝ) :
    HasDerivAt (fun t => avg ν (line f g t) h) (cov ν (line f g u) h g) u := by
  have p := (w.pos (f := line f g u) (by unfold line; fun_prop)).ne'
  have a := (w.numerator c d e u).div (w.partition c d u) p
  unfold cov avg
  convert a using 1 <;> first | rfl | field_simp

theorem log_part (d : Continuous g) (u : ℝ) :
    HasDerivAt (fun t => log (part ν (fun x => t*g x)))
      (avg ν (fun x => u*g x) g) u := by
  have a := w.partition (continuous_const (y := (0:ℝ))) d u
  have p := w.pos (f := line (fun _ => 0) g u) (by unfold line; fun_prop)
  have l (t) : line (fun _ => 0) g t = fun x => t*g x := by funext; simp [line]
  simpa only [avg,l] using a.log p.ne'

theorem change (c : Continuous f) (d : Continuous g) (e : Continuous h) {B : ℝ}
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1, |cov ν (line f (fun x => g x - f x) t) h
      (fun x => g x - f x)| ≤ B) : |avg ν g h - avg ν f h| ≤ B := by
  have a := w.response (g := fun x => g x - f x) c (d.sub c) e
  obtain ⟨t,ht,r⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun u => (a u).continuousAt)).continuousOn
    (fun u _ => a u)
  have q := b t ht
  change |cov ν (line f (fun x => g x - f x) t) h (fun x => g x - f x)| ≤ B at q
  rw [r] at q
  have l : line f (fun x => g x - f x) 0 = f := by funext; simp [line]
  have m : line f (fun x => g x - f x) 1 = g := by funext; simp [line]
  simpa [l,m] using q
end Window

end YMCS.Gibbs
end
