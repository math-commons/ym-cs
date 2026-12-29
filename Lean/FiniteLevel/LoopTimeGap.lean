import LoopTimeTests
/-!
# Full and reduced gaps coincide, activity requires a positive-time signal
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

open CommonTime
variable [CompleteSpace E] {μ : ℝ}

lemma invariant_reduced (x : support A) :
    invariant (reduced A) x ↔ invariant A x := by
  constructor
  · intro h s
    rw [← reduced_apply,h]
  intro h s
  exact Subtype.ext ((reduced_apply _ _ _).trans (h s))

lemma excited_project (x : E) :
    excited (reduced A) (project A x) ↔ excited A x := by
  constructor
  · intro h y p
    let z : support A := ⟨y,invariant_mem A p⟩
    have u := h z ((invariant_reduced A _).mpr p)
    rw [inner_project] at u
    exact u
  intro h y p
  rw [inner_project]
  exact h _ ((invariant_reduced _ _).mp p)

lemma sharp_project (x : E) :
    sharp (reduced A) μ (project A x) ↔ sharp A μ x := by
  constructor
  · intro h s
    rcases (show 0 ≤ s from bot_le).eq_or_lt with e|e
    · simp [← e,A.start]
    have u := h s
    rw [Submodule.coe_norm,reduced_apply,propagate_project A e] at u
    exact u.trans (mul_le_mul_of_nonneg_left (project_short _ _) (Real.exp_pos _).le)
  intro h s
  rcases (show 0 ≤ s from bot_le).eq_or_lt with e|e
  · simp [← e,(reduced A).start]
  have k (t : ℝ≥0) (p : 0 < t) :
      ‖A.T s (A.T t x)‖ ≤ Real.exp (-(s:ℝ)*μ) * ‖A.T t x‖ :=
    CommonTime.fast_shift A (show x ∈ CommonTime.fast A μ from h) t s
  have u := right_limit A x
  have z := le_of_tendsto_of_tendsto (((A.T s).continuous.tendsto _ |>.comp u).norm)
    (u.norm.const_mul (Real.exp (-(s:ℝ)*μ)))
    (Eventually.mono self_mem_nhdsWithin fun t p => k t p)
  rw [Submodule.coe_norm,reduced_apply]
  exact z

theorem gap_reduced : Gap (reduced A) μ ↔ Gap A μ := by
  constructor
  · intro g x h
    exact (sharp_project A x).mp (g _ ((excited_project _ _).mpr h))
  intro g x h
  have e := (excited_project A (x:E))
  have u := sharp_project A (μ:=μ) (x:E)
  rw [project_self] at u e
  exact u.mpr (g _ (e.mp h))

lemma reduced_echo (x : E) {t : ℝ≥0} (p : 0 < t) :
    ⟪project A x,(reduced A).T t (project A x)⟫_ℂ = ⟪x,A.T t x⟫_ℂ := by
  rw [project_inner,reduced_apply,propagate_project A p]

lemma reduced_energy (x : E) {n : ℕ} (p : 0 < n) :
    CommonTime.energy (reduced A) (project A x) n = CommonTime.energy A x n := by
  have u (m : ℕ) (k : 0 < m) :
      CommonTime.step (reduced A) (project A x) m = CommonTime.step A x m := by
    rw [gradient,gradient,reduced_echo A x (by exact_mod_cast k),
      reduced_echo A x (by positivity)]
  rw [energy_step,energy_step,u _ p,u _ (Nat.succ_pos _)]

theorem gap_support {I : Type} {u : I → E} (gen : generates A u) (p : 0 < μ) :
    Gap A μ ↔ ∀ i, Below (distribution A (u i)) (Real.exp (-μ)) := by
  constructor
  · intro g i
    exact cutoff_step A _ (Real.exp_pos _).le
      ⟨_,(Eventually.of_forall (bounded_step A g (u i))).frequently⟩
  intro h
  exact CommonTime.transfer A gen fun i => fast_delta A p (cutoff_rate _ _ (h i))

end Transfer

#print axioms Transfer.invariant_reduced
#print axioms Transfer.excited_project
#print axioms Transfer.sharp_project
#print axioms Transfer.gap_reduced
#print axioms Transfer.reduced_echo
#print axioms Transfer.reduced_energy
#print axioms Transfer.gap_support

end YMCS.Torus.WilsonLoop.Time
