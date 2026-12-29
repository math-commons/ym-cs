import CloverShellCondition
/-! The full product and the product of individual exterior fields have the same integrals against all exterior tests. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

def bundle (F : Fin n → Field N → ℂ) (U : Field N) := ∏ i, F i U

def blurred (B : Fin n → Set (Site N)) (F : Fin n → Field N → ℂ) (β : ℝ) :=
  bundle (fun i => relax (B i) β (F i))

lemma union_detached (q : ∀ i, Detached (B i) f) : Detached (⋃ i, B i) f := by
  have e (s : Finset (Fin n)) : Detached (⋃ i ∈ s, B i) f := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      intro U V
      have g : refresh ∅ U V = U := by funext e; simp [refresh]
      rw [g]
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact detached_union (q i) ih
  simpa using e univ

lemma blurred_fixed (c : Islands B F) (β : ℝ) : Detached (⋃ i, B i) (blurred B F β) := by
  refine union_detached fun i => detached_prod (F:=fun j => relax (B j) β (F j)) univ ?_
  intro j _
  by_cases d : i = j
  · subst j
    exact relax_fixed _ _ _
  exact relax_away (c.pairwise j i (Ne.symm d)) β (c.away i j d)

lemma test_stage (c : Islands B F) (β : ℝ) (b : Continuous h)
    (q : Detached (⋃ j, B j) h) (i : Fin n) :
    expectation β 0 (fun U => bundle (stage B F β i.val) U * h U) =
      expectation β 0 (fun U => bundle (stage B F β (i.val+1)) U * h U) := by
  have d : Detached (B i) h := nested (Set.subset_iUnion B i) q
  simp only [bundle,before,after_one,mul_assoc]
  exact test_against _ β (c.cont i) (h:=fun U => others B F β i U*h U)
    ((others_cont c β i).mul b) (detached_mul (others_away c β i) d)

end YMCS.Marked.Shell
end
