import LocalLogChart
import IndependentWilson

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonFree
open Vacuum Vacuum.Slice Vacuum.Angular YMCS.Evaluation YMCS.MeanSeries
noncomputable section
variable {N : Shape} {r K ρ η : ℝ}
open scoped Matrix.Norms.L2Operator

def parameter (ρ : ℝ) (U : Field N) : Space N := fun e i => angle (U e) i / ρ

structure Window (r K ρ η : ℝ) : Prop where
  disk : Disk r K ρ
  rad : 0 < ρ
  pos : 0 < η
  access : ∀ u : SU, dist u 1 < η → put (angle u) = u ∧ ∀ i, |angle u i| < ρ

theorem window_exists : ∃ r K ρ η, Window r K ρ η := by
  obtain ⟨r,K,d⟩ := uniform_propagator
  obtain ⟨ρ,h,t⟩ := disk_size d
  obtain ⟨η,e,b⟩ := uniform_ball h
  exact ⟨r,K,ρ,η,t ρ h.le le_rfl,h,e,b⟩

variable (a : Window r K ρ η) {U W : Field N}
include a

lemma param_small (h : Small η U) : Cube (parameter ρ U) := by
  intro e i
  have k := (a.access _ ((deq _ _).symm ▸ h e)).2 i
  rw [parameter,abs_div,abs_of_pos a.rad]
  exact (div_le_one a.rad).mpr k.le

lemma param_eq (h : Small η U) : chart ρ (parameter ρ U) = U := by
  funext e
  have he : dist (U e) 1 < η := by rw [← deq]; exact h e
  have t : (fun i => ρ * parameter ρ U e i) = angle (U e) := by
    funext i
    rw [parameter,mul_div_cancel₀ _ a.rad.ne']
  change put (fun i => ρ * parameter ρ U e i) = U e
  rw [t,(a.access _ he).1]

lemma physical_nz (h : Small η U) (k : ℤ) : determinant k U ≠ 0 := by
  obtain ⟨_,g⟩ := rooted a.disk N k
  exact (param_eq a h) ▸ g.nz _ (param_small a h)

variable {k : ℤ} {F : Site N → Family N} (f : RootLaw N k r K ρ F)

def localValue (a : Window r K ρ η) (F : Site N → Family N) (h : Small η U)
    (t : Small η W) (x : Site N) :=
  evaluate (sample (param_small a h) (param_small a t)) (F x)

include f

lemma physical_exp (h : Small η U) (t : Small η W) :
    Complex.exp (∑ x, localValue a F h t x) = determinant k W / determinant k U := by
  have e := f.value (param_small a h) (param_small a t)
  rw [param_eq a h,param_eq a t] at e
  exact e

lemma physical_zero (h : Small η U) (x : Site N) : localValue a F h h x = 0 :=
  f.diagonal _ _

lemma physical_pair (g : Frames N) (h : Small η U) (t : Small η W)
    (h' : Small η (rotate g U)) (t' : Small η (rotate g W)) (x : Site N) :
    localValue a F h' t' x = localValue a F h t x := by
  exact f.invariant (param_small a h) (param_small a t) (param_small a h') (param_small a t') g
    (by rw [param_eq a h',param_eq a h]) (by rw [param_eq a t',param_eq a t]) x


end
end YMCS.Torus.WilsonFree
