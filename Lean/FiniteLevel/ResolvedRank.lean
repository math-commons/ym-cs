import ResolvedRows
/-!
# Every tail of the connected moment matrix has independent rows
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}


theorem Tests.rank (v : Tests f d) (h : Continuous f) (a : Normalized d) (t : ℕ) :
    LinearIndependent ℂ (row f d t) := by
  rw [linearIndependent_iff']
  intro s c z j u
  by_contra g
  have nz : combo f d s c ≠ 0 := by
    intro eq
    have p := combo_coeff f d s c u
    rw [eq,coeff_zero] at p
    exact g p.symm
  obtain ⟨m,w⟩ := v _ (mul_ne_zero nz (pow_ne_zero t X_ne_zero))
  apply w
  rw [mul_assoc,← pow_add,rows h a,z]
  rfl

theorem rank (h : Continuous f) (m : Nonatomic f) (a : Normalized d) (t : ℕ) :
    LinearIndependent ℂ (row f d t) :=
  (detects h m a).rank h a t

theorem plaquette_rank (x : Site N) {i j : Axis} (v : i ≠ j) (u : 1 < (N j).val)
    (a : Normalized d) (t : ℕ) :
    LinearIndependent ℂ (row (plaquette x i j) d t) :=
  rank (scalar_cont.comp (face_continuous _ _ _)) (diffuse x v u) a t

#print axioms Tests.rank
#print axioms rank
#print axioms plaquette_rank

end YMCS.Resolved
