import JetPolynomial

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

namespace Scalar
variable {X J L : Type*} [Fintype X] (F : Series X)

open MvPolynomial

def cast {U : Type*} (u : U → ℝ) := fun i => (u i : ℂ)

omit [Fintype X] in
theorem determine (P Q : MvPolynomial L ℂ)
    (h : ∀ u : L → ℝ, eval (cast u) P = eval (cast u) Q) : P = Q := by
  refine funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  intro x hx
  have hv (i) : ∃ y : ℝ, (y:ℂ) = x i := hx i (Set.mem_univ i)
  choose u hu using hv
  rw [← show cast u = x from funext hu]
  exact h u

def jetC (n : ℕ) (A : X → ℝ) := form F n (RingHom.id ℂ) (cast A)

def grad {R : Type*} [Sub R] (a b : X → L) (φ : L → R) := fun i => φ (b i) - φ (a i)

variable (a b : X → L)

theorem pure (d : ℕ) (h : ∀ φ : L → ℝ, jetC F d (grad a b φ) = 0)
    (g : L → Series J) : jet F (grad a b g) d = 0 := by
  let Z : X → MvPolynomial L ℂ := grad a b MvPolynomial.X
  have eq : form F d C Z = 0 := by
    apply determine
    intro u
    rw [map_zero,change F d C Z _ (RingHom.id ℂ) (cast (grad a b u))
      (fun _ => eval_C _) (fun i => by simp [Z,grad,cast])]
    exact h u
  have p := congrArg (eval₂Hom (const J) g) eq
  rw [map_zero,change F d C Z _ (const J) (grad a b g) (fun _ => eval₂Hom_C _ _ _)
    (fun i => by simp [Z,grad]),equals] at p
  exact p

theorem mixed (h : ∀ (A : X → ℝ) (φ : L → ℝ),
    jetC F 2 A = jetC F 2 (A-grad a b φ)) (A : X → Series J) (g : L → Series J) :
    jet F A 2 = jet F (A-grad a b g) 2 := by
  let U : X → MvPolynomial (X ⊕ L) ℂ := fun i => MvPolynomial.X (.inl i)
  let Z := grad a b (fun j => (MvPolynomial.X (.inr j) : MvPolynomial (X ⊕ L) ℂ))
  have eq : form F 2 C U = form F 2 C (U-Z) := by
    apply determine
    intro u
    let v := fun i => u (.inl i)
    let x := fun j => u (.inr j)
    rw [change F 2 C U _ (RingHom.id ℂ) (cast v) (fun _ => eval_C _) (fun i => eval_X _),
      change F 2 C (U-Z) _ (RingHom.id ℂ) (cast (v-grad a b x))
        (fun _ => eval_C _) (fun i => by simp [U,Z,grad,cast,v,x])]
    exact h v x
  have p := congrArg (eval₂Hom (const J) (Sum.elim A g)) eq
  rw [change F 2 C U _ (const J) A (fun _ => eval₂Hom_C _ _ _)
    (fun i => by simp [U]),
    change F 2 C (U-Z) _ (const J) (A-grad a b g) (fun _ => eval₂Hom_C _ _ _)
      (fun i => by simp [U,Z,grad]),equals,equals] at p
  exact p

end Scalar

end
end YMCS.Ward
