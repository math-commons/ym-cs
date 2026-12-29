import LoopTimePower
/-!
# The common null space of all strictly positive time transfers
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

abbrev contact := (A.T 1).ker

def support := (contact A)ᗮ

lemma kill_later {t s : ℝ≥0} {x : E} (a : t ≤ s) (h : A.T t x = 0) :
    A.T s x = 0 := by
  obtain ⟨u,rfl⟩ := exists_add_of_le a
  rw [add_comm,A.law,h,map_zero]

lemma kill_half {t : ℝ≥0} {x : E} (h : A.T (t+t) x = 0) : A.T t x = 0 := by
  rw [← inner_self_eq_zero (𝕜:=ℂ),A.symm,← A.law,h,inner_zero_right]

lemma kill_multiple {x : E} (t : ℝ≥0) (n : ℕ) (h : A.T ((n+1:ℝ≥0)*t) x = 0) :
    A.T t x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply kill_half
    refine kill_later A ?_ h
    rw [Nat.cast_add,Nat.cast_one,← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl le_add_self) (by positivity)

lemma kill_all {x : E} {s : ℝ≥0} (h : A.T s x = 0) {t : ℝ≥0} (p : 0 < t) :
    A.T t x = 0 := by
  obtain ⟨n,k⟩ := exists_nat_gt (s/t)
  exact kill_multiple A t n (kill_later A
    (((div_lt_iff₀ p).mp (k.trans (lt_add_one _))).le) h)

theorem kernel {t : ℝ≥0} (p : 0 < t) : (A.T t).ker = contact A := by
  ext x
  exact ⟨fun h => kill_all A (x:=x) (s:=t) h zero_lt_one,fun h =>
    kill_all A (x:=x) (s:=1) h p⟩

lemma in_support {t : ℝ≥0} (p : 0 < t) (x : E) : A.T t x ∈ support A := by
  rw [support,← kernel A p,Submodule.mem_orthogonal]
  intro y h
  have q : A.T t y = 0 := h
  rw [← A.symm,q,inner_zero_left]

lemma support_closed : IsClosed (support A : Set E) := Submodule.isClosed_orthogonal _

variable [CompleteSpace E]

instance completeSupport : CompleteSpace (support A) :=
  (support_closed A).completeSpace_coe

lemma adjoint_eq (t : ℝ≥0) : ContinuousLinearMap.adjoint (A.T t) = A.T t := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,A.symm]

theorem closed_range {t : ℝ≥0} (p : 0 < t) :
    (A.T t).range.topologicalClosure = support A := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,ContinuousLinearMap.orthogonal_range,
    adjoint_eq,kernel A p]
  rfl

omit [CompleteSpace E] in
lemma no_contact {x : E} (h : x ∈ support A) {t : ℝ≥0} (p : 0 < t)
    (q : A.T t x = 0) : x = 0 := by
  have u : x ∈ contact A := by rw [← kernel A p]; exact q
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h x u)

end Transfer

#print axioms Transfer.kill_later
#print axioms Transfer.kill_half
#print axioms Transfer.kill_multiple
#print axioms Transfer.kill_all
#print axioms Transfer.kernel
#print axioms Transfer.in_support
#print axioms Transfer.support_closed
#print axioms Transfer.completeSupport
#print axioms Transfer.adjoint_eq
#print axioms Transfer.closed_range
#print axioms Transfer.no_contact

end YMCS.Torus.WilsonLoop.Time
