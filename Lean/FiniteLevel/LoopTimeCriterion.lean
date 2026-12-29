import LoopTimeEndpoint
/-!
# A lattice criterion for strong continuity at zero on the unreduced OS space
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

open Transfer
variable [CompleteSpace E] {I : Type} {G : Grid I} {f : Filter I} {l : ℕ} {s : ℝ≥0}

lemma Model.reaches (A : Model S E) (x : History) {r D : ℝ} (p : 0 < r)
    (h : ∀ τ : ℝ≥0, 0 < τ → (τ:ℝ) ≤ r →
      r * ((overlap S x x).re - (overlap S x (later τ x)).re) ≤ (τ:ℝ) * D) :
    A.state x ∈ Transfer.support A.flow := by
  have a : Tendsto (fun τ : ℝ≥0 => (τ:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousWithinAt
  have z := le_of_tendsto_of_tendsto ((A.contact_limit x).const_mul r) (a.mul_const D)
    (show ∀ᶠ τ in 𝓝[>] (0:ℝ≥0),
       r * ((overlap S x x).re - (overlap S x (later τ x)).re) ≤ (τ:ℝ) * D from by
      filter_upwards [self_mem_nhdsWithin,a.eventually_lt_const p] with τ u v
      exact h _ u v.le)
  rw [zero_mul] at z
  have v := (mul_le_mul_iff_right₀ p).mp (z.trans_eq (mul_zero r).symm)
  rw [← Submodule.starProjection_eq_self_iff,eq_comm,← sub_eq_zero,← norm_eq_zero,
    ← sq_eq_zero_iff]
  exact le_antisymm v (sq_nonneg _)

lemma Model.step_support (A : Model S E) (a : G.HasLimit f l S) (h : 0 < s)
    {i : ℕ} {x : History} {D : ℝ} (q : G.StepBound f l i s x D) :
    A.M i (A.state (later s x)) ∈ Transfer.support A.flow := by
  rw [A.insert]
  have y : (0:ℝ) < s := h
  exact A.reaches _ (r:=(s:ℝ)/4) (D:=2+(s:ℝ)/4*D/2) (by positivity)
    (fun _ u v => a.endpoint q (by linarith only [y]) u v)

theorem Model.no_jump_of_steps (A : Model S E) (a : G.HasLimit f l S) (h : 0 < s)
    (q : ∀ (i : ℕ) (x : History), ∃ D : ℝ, G.StepBound f l i s x D) : NoJump S := by
  refine (A.delayed_test h).mpr fun i x => (A.increment_zero_iff _ _ (A.delayed _ h)).mpr ?_
  obtain ⟨D,b⟩ := q i x
  exact A.step_support a h b

theorem Model.continuous_of_steps (A : Model S E) (a : G.HasLimit f l S) (h : 0 < s)
    (q : ∀ (i : ℕ) (x : History), ∃ D : ℝ, G.StepBound f l i s x D) (x : E) :
    Continuous (fun t => A.flow.T t x) :=
  A.continuous_iff.mp (A.no_jump_of_steps a h q) _

#print axioms Model.reaches
#print axioms Model.step_support
#print axioms Model.no_jump_of_steps
#print axioms Model.continuous_of_steps

end YMCS.Torus.WilsonLoop.Time
