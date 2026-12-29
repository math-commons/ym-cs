import FreezeReversal

/-!
# Translations along a cut preserve both halves of a reflected pair
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

lemma push_zero (d : Axis) (f : Input → ℂ) : push d 0 f = f := by
  funext U
  refine congrArg f (funext fun z => congrArg U ?_)
  obtain ⟨x,i⟩ := z
  exact Prod.ext (funext fun j => by simp [row]) rfl

lemma push_add (d : Axis) (s t : ℕ) (f : Input → ℂ) :
    push d (s+t) f = push d s (push d t f) := by
  funext U
  refine congrArg f (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
  simp only [row]
  split <;> simp [add_assoc]

lemma push_other (v : e ≠ d) (s t : ℕ) (f : Input → ℂ) :
    push d s (push e t f) = push e t (push d s f) := by
  funext U
  refine congrArg f (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
  simp only [row]
  split_ifs <;> simp_all

lemma push_back (v : e ≠ d) (s r : ℕ) (f : Input → ℂ) :
    back d r (push e s f) = push e s (back d r f) := by
  funext U
  refine congrArg conj (congrArg f (funext fun z => ?_))
  have b : endRow r r d (row e s z.1) z.2 = row e s (endRow r r d z.1 z.2) := by
    funext i
    simp only [row,endRow]
    split_ifs <;> simp_all
  simp only [endView,b]

lemma With.push (y : With d r f) (v : e ≠ d) (s : ℕ) : With d r (Freeze.push e s f) := by
  refine ⟨y.1.push _ _,fun U V h => y.2 _ _ ?_⟩
  intro x i a b
  apply h (row e s x) i <;> simpa [row,Ne.symm v]

lemma law_shift (u : Continuous f) (β : ℝ) (l : ℕ) (d : Axis) (s : ℕ) :
    law β l (push d s f) = law β l f := by
  cases s with
  | zero => rw [push_zero]
  | succ s =>
    refine congrArg (limUnder atTop) (funext fun t => ?_)
    let N := dim t t t
    have v : push d (s+1) f = f ∘ offsetView s d := by
      funext U
      refine congrArg f (funext fun z => congrArg U (Prod.ext (funext fun i => ?_) rfl))
      simp only [row,offsetRow]
      split <;> omega
    rw [v,cubeRead,cubeRead,atBox,atBox,signed,signed]
    symm
    rw [same_expectation (slide_law (jump N s d)) (fun U => density_slide _ U β l) _
      (u.comp input_cont)]
    exact congrArg (expectation β (l:ℤ)) (funext fun U => congrArg f (offset_slide s d U))

#print axioms push_zero
#print axioms push_add
#print axioms push_other
#print axioms push_back
#print axioms With.push
#print axioms law_shift

end YMCS.Marked.Corner.Freeze
