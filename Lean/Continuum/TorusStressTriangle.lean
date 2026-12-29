import TorusStressExact
/-! A triangular signed integral is precisely the discrepancy between a secant and the point reading. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {G : ι → ℝ → ℝ}

def wedge (f : ℝ → ℝ) (t : ℝ) :=
  (∫ s in (1:ℝ)..t, (t-s)*f s) / (t-1)

lemma wedge_deriv (p : Primitive B F) (d : Primitive F G) (i : ι) (t : ℝ)
    (m : 0 < x) :
    HasDerivAt (fun s => B i s + (t-s)*F i s) ((t-x)*G i x) x := by
  have h := (p i x m).add (((hasDerivAt_id' x).const_sub t).mul (d i x m))
  convert h using 1 <;> first | rfl | ring

theorem wedge_eq (p : Primitive B F) (d : Primitive F G) (c : ∀ i, OnPos (G i))
    (i : ι) (r : 0 < t) (h : t ≠ 1) :
    wedge (G i) t = chord (B i) t - F i 1 := by
  have v : ContinuousOn (fun s => (t-s)*G i s) (Set.uIcc 1 t) :=
    (continuousOn_const.sub continuousOn_id).mul ((c i).on_span r)
  have e : (∫ s in (1:ℝ)..t, (t-s)*G i s) =
      (B i t + (t-t)*F i t) - (B i 1 + (t-1)*F i 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun s => B i s + (t-s)*F i s)
      (fun _ j => wedge_deriv p d i t (pos_span r j)) v.intervalIntegrable
  rw [wedge,e,chord]
  have n := sub_ne_zero.mpr h
  field_simp
  ring

lemma wedge_mul (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    wedge (fun s => a*f s) t = a*wedge f t := by
  rw [wedge,wedge,← mul_div_assoc,← intervalIntegral.integral_const_mul]
  exact congrArg (· / (t-1)) (intervalIntegral.integral_congr fun _ _ => by ring)

end YMCS.Marked.Stress
end
