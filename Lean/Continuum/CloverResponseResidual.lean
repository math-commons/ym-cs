import CloverResponseSchwarz
/-! Subtract any exterior approximation of the determinant exactly, before estimating its size. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def fluct (S : Set (Site N)) (β : ℝ) (f h : Field N → ℂ) (U : Field N) :=
  (f U - relax S β f U) * h U

lemma fluct_cont (S : Set (Site N)) (β : ℝ) (b : Continuous f) (c : Continuous h) :
    Continuous (fluct S β f h) :=
  (b.sub (relax_cont S β b)).mul c

lemma orthogonal (β : ℝ) (b : Continuous f) (c : Continuous h) (e : Detached S h)
    (a : Continuous D) (y : Detached S D) :
    expectation β 0 (fun U => D U * fluct S β f h U) = 0 := by
  let H := fun U => D U * h U
  have q : Detached S H := by
    intro U V
    simp only [H,e U V,y U V]
  have g : Continuous H := a.mul c
  have j (U : Field N) : D U * fluct S β f h U =
      f U * H U - relax S β f U * H U := by unfold fluct H; ring
  simp only [j]
  rw [avg_sub (f:=fun U => f U * H U) (h:=fun U => relax S β f U * H U)
      (b.mul g) ((relax_cont S β b).mul g),test_against S β b g q,sub_self]

theorem reduce_det (β : ℝ) (k : ℤ) (b : Continuous f) (c : Continuous h) (e : Detached S h)
    (a : Continuous D) (y : Detached S D) :
    expectation β 0 (fun U => (determinant k U-D U)*fluct S β f h U) =
      expectation β 0 (fun U => determinant k U*fluct S β f h U) := by
  have d := fluct_cont S β b c
  simp only [sub_mul]
  rw [avg_sub (f:=fun U => determinant k U*fluct S β f h U)
    (h:=fun U => D U*fluct S β f h U) ((determinant_continuous _).mul d) (a.mul d),
    orthogonal β b c e a y,sub_zero]

end YMCS.Marked.Replicas
end
