import CloverResponseRegular
/-! The exact integration-by-parts formula for a signed covariance row with an affine weight. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def primitive (r : Mesh 1) (k : ℤ) (v t : ℝ) :=
  (t-v) * drive r k t - balance r k t

lemma primitive_deriv (r : Mesh 1) (k : ℤ) (v : ℝ) (p : 0 < t) :
    HasDerivAt (primitive r k v) ((t-v)*bend r k t) t := by
  have h := (((hasDerivAt_id' t).sub_const v).mul (bend_deriv r k p)).sub
    (differential r k p)
  rw [one_mul,add_sub_cancel_left] at h
  exact h

theorem ramp (r : Mesh 1) (k : ℤ) (v : ℝ) (p : 0 < t) (q : 0 < u) :
    (∫ x in t..u, (x-v)*bend r k x) = primitive r k v u - primitive r k v t := by
  have h : ∀ x ∈ Set.uIcc t u, 0 < x := fun _ e => lt_of_lt_of_le (lt_min p q) e.1
  have c : ContinuousOn (fun x => (x-v)*bend r k x) (Set.uIcc t u) :=
    fun x e => ((continuousAt_id.sub continuousAt_const).mul
      (bend_cont r k (h x e))).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x e => primitive_deriv r k v (h x e)) c.intervalIntegrable

def hat (r : Mesh 1) (k : ℤ) (t u v : ℝ) :=
  (∫ x in t..u, (x-t)*bend r k x) / (u-t) -
    (∫ x in u..v, (x-v)*bend r k x) / (v-u)

theorem hat_eq (r : Mesh 1) (k : ℤ) (p : 0 < t) (q : t < u) (s : u < v) :
    hat r k t u v = (balance r k v - balance r k u) / (v-u) -
      (balance r k u - balance r k t) / (u-t) := by
  have a := p.trans q
  have b := a.trans s
  rw [hat,ramp r k _ p a,ramp r k _ a b]
  have g := (sub_pos.mpr q).ne'
  have d := (sub_pos.mpr s).ne'
  unfold primitive
  field_simp
  ring

end YMCS.Marked.Replicas
end
