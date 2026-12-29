import ThreeCross
import WilsonStripe
/-!
# Ordinary signed log traces on arbitrary site counts
Allow an arbitrary common real subtraction per site before sampling.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

open Stress Torus.ObservationGrid

def site (β : ℝ) (k : ℤ) (a : ℝ) : Grid := fun t x y =>
  exp (leafLog β k t x y - a * t * x * y)

variable {β : ℝ} {k : ℤ} {a : ℝ} {h : ℕ}

lemma site_swap (z : 0 ≤ β) (k : ℤ) (a : ℝ) (t x y : ℕ) :
    site β k a t x y = site β k a t y x := by
  unfold site leafLog
  rw [real_exchange z]
  congr 1
  ring

lemma site_flip (z : 0 ≤ β) (k : ℤ) (a : ℝ) (t x y : ℕ) :
    site β k a t x y = site β k a x t y := by
  have e : leafLog β k t y x = leafLog β k x t y := by
    simpa only [ShortTrace.normalized,mul_zero,sub_zero,leafLog] using rearrange z k 0 t y x
  rw [site_swap z k a t x y,site,site,e]
  congr 1
  ring

lemma site_sampled (z : 0 ≤ β) (k : ℤ) (a : ℝ) (p : 2 ≤ h) (x y : ℕ) :
    ∃ w, Padded (fun n => site β k a (h*n) x y) w := by
  have g := (bare_valid k x y z).sampled p
  let w := sampledPower (bareList k β x y) h
  let D := exp (-a*h*x*y)
  have v : 0 < D := exp_pos _
  refine ⟨fun i => w i*D,fun i => mul_nonneg (g.1 i) v.le,
    fun _ _ e => mul_le_mul_of_nonneg_right (g.2.1 e) v.le,?_⟩
  intro n u
  have c := (g.2.2 n u).mul_right (D^n)
  simp only [site,mul_pow]
  unfold D at c
  rw [← exp_nat_mul,← exp_add] at c
  rw [show leafLog β k (h*n) x y - a * ↑(h*n) * x * y =
      leafLog β k (h*n) x y + n * (-a*h*x*y) by push_cast; ring]
  rwa [exp_nat_mul] at c

lemma exp_mid {x y z : ℝ} (q : 2*y ≤ x + z) : 2*exp y ≤ exp x + exp z := by
  have a := exp_le_exp.mpr q
  rw [two_mul,exp_add,exp_add] at a
  nlinarith only [a,sq_nonneg (exp x-exp z),exp_pos x,exp_pos y,exp_pos z]

theorem site_block (z : 0 ≤ β) (k : ℤ) (a : ℝ) (p : 2 ≤ h) :
    Block (site β k a) h := by
  refine ⟨fun y => ⟨by omega,fun t x => site_flip z k a t x y,
    fun x => site_sampled z k a p x y,?_⟩,site_swap z k a⟩
  intro t i j n e
  simp only [layer,site_flip z k a t]
  unfold site
  apply exp_mid
  have g := single_mid z k h t y (by omega) i j n e
  have v : (j:ℝ)+j = i+n := by exact_mod_cast e
  push_cast
  linarith only [g,congrArg (fun x => a*x*t*y) v]

end SingleCut

#print axioms SingleCut.site_swap
#print axioms SingleCut.site_flip
#print axioms SingleCut.site_sampled
#print axioms SingleCut.exp_mid
#print axioms SingleCut.site_block

end FiveBox
end YMCS.Marked.FiniteLevel
