import CloverShellWeight
/-! Detach all links that do not touch a marked clover, with closure under products and finite unions. -/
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

lemma detached_mul (b : Detached T f) (c : Detached T h) :
    Detached T (fun U => f U*h U) := by
  intro U V
  simp only [b U V,c U V]

lemma detached_sub (b : Detached T f) (c : Detached T h) :
    Detached T (fun U => f U-h U) := by
  intro U V
  simp only [b U V,c U V]

lemma detached_union (b : Detached S f) (c : Detached T f) : Detached (S ∪ T) f := by
  intro U V
  have a : refresh (S ∪ T) U V = refresh S (refresh T U V) V := by
    funext e
    by_cases g : e.1 ∈ S <;> simp [refresh,g]
  rw [a,b _ _,c _ _]

lemma detached_prod (t : Finset (Fin n)) (q : ∀ i ∈ t, Detached T (F i)) :
    Detached T (fun U => ∏ i ∈ t, F i U) := fun U V =>
  prod_congr rfl (fun i e => q i e U V)

lemma fluct_away (a : Isolated S T) (β : ℝ) (b : Detached T f) (c : Detached T h) :
    Detached T (fluct S β f h) :=
  detached_mul (detached_sub b (relax_away a β b)) c

lemma detach_others (β : ℝ) (i : Fin n) (a : ∀ j, Isolated (B j) T)
    (q : ∀ j, Detached T (F j)) :
    Detached T (others B F β i) := by
  refine detached_prod (F:=stage B F β i.val) _ fun j _ => ?_
  unfold stage
  split
  · exact relax_away (a j) β (q j)
  exact q j

end YMCS.Marked.Shell
end
