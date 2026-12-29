import CircuitRank

/-!
# Exact cancellation and full periods in a transverse displacement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

open InfiniteBox (quad quad_limit)
variable {U : ι → ℕ → (Fin 2 → ℂ) → ℝ} {P : ι → ℝ}
variable {z : PairIndex d → ℝ}

open Five.Exterior.Slab.AlongTime
variable {a₀ b₀ r₀ n₀ s₀ t₀ : ι → ℕ} {β₀ : ι → ℝ} {L₀ : ι → Fin m → Input → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {f₀ g₀ : Input → ℂ} {F₀ G₀ : ι → Input → ℂ}

variable {Z : ι → Fin m → ℂ}

open Cyclic
variable {o : Axis} {i₀ j₀ : ℕ}

lemma box_shift (u : Continuous f₀) (β : ℝ) (l a b t : ℕ) (o : Axis) (s : ℕ) :
    atBox β l (push o s f₀) a b t = atBox β l f₀ a b t := by
  cases s with
  | zero => rw [push_zero]
  | succ s =>
    let N := dim t a b
    have v : push o (s+1) f₀ = f₀ ∘ offsetView s o := by
      funext U
      refine congrArg f₀ (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
      simp only [Freeze.row,offsetRow]
      split <;> omega
    rw [v,atBox,atBox,signed,signed]
    symm
    rw [same_expectation (slide_law (jump N s o)) (fun U => density_slide _ U β l) _
      (u.comp input_cont)]
    exact congrArg (expectation β (l:ℤ)) (funext fun U => congrArg f₀ (offset_slide s o U))

lemma box_pair_shift (v : With 2 r f₀) (w : With 2 r g₀) (z : o ≠ 2)
    (β : ℝ) (l a b s t k : ℕ) :
    atBox β l (face 2 r s (push o k f₀) (push o k g₀)) a b t =
      atBox β l (face 2 r s f₀ g₀) a b t := by
  rw [← box_shift (face_cont v.1.cont w.1.cont 2 r s) β l a b t o k,
    Freeze.face,push_other z,push_back z]
  rfl

lemma push_wrap {N : Shape} (U : Torus.Field N) (f : Input → ℂ)
    (o : Axis) (k p : ℕ) : push o (k+p*(N o).val) f (input U) = push o k f (input U) := by
  refine congrArg f (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
  change (↑(Freeze.row o (k+p*(N o).val) z.1 i) : ZMod (N i).val) =
    ↑(Freeze.row o k z.1 i)
  by_cases e : i = o
  · subst i
    simp [Freeze.row]
  simp [Freeze.row,e]

lemma box_wrap (β : ℝ) (l a b t k p : ℕ) (o : Axis) (f g : Input → ℂ) :
    atBox β l (push o (k+p*(dim t a b o).val) f * g) a b t =
      atBox β l (push o k f * g) a b t := by
  rw [atBox,atBox,signed,signed]
  exact congrArg (expectation β (l:ℤ))
    (funext fun U => congrArg (· * g (input U)) (push_wrap U f o k p))

#print axioms box_shift
#print axioms box_pair_shift
#print axioms push_wrap
#print axioms box_wrap

end YMCS.Marked.Corner.Circuit
