import DominanceThreshold

/-!
# Wrap a reflected strip at the origin of a periodic field
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Dominance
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

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

open Freeze
open Five.Exterior.Counts (RangeCost stretch distanceRate excessAt toll slope diag)
variable {M E : ℝ} {t₂ : ℕ}

open Five.Exterior.Counts (excess_line excess_rotate stretch_pos toll_nn toll_succ toll_zero)
variable {J₀ : ℕ}

open Five.Exterior.Counts (discarded split_heat retained_range size_hi)

open Clover (mirrorSite pointwise)

lemma mirror_add (x v : Site N) (p : v d = 0) :
    mirrorSite d (x+v) = mirrorSite d x + v := by
  funext i
  by_cases e : i=d
  · subst i
    simp [Clover.pointwise,p]
  simp [Clover.pointwise,e]

lemma mirror_slide (A : Field N) (v : Site N) (p : v d = 0) :
    mirrorField d (slide v A) = slide v (mirrorField d A) := by
  funext x
  obtain ⟨x,i⟩ := x
  change mirrorField d (slide v A) (x,i) = mirrorField d A (x+v,i)
  by_cases t : i=d
  · subst i
    rw [Clover.parallel,Clover.parallel,mirror_add _ _ p,add_sub_right_comm]
    rfl
  rw [Clover.across _ _ _ t,Clover.across _ _ _ t,mirror_add _ _ p]
  rfl

lemma twice_move (F : Field N → ℂ) (v : Site N) (p : v d = 0) :
    twice d (F ∘ slide v) = twice d F ∘ slide v := by
  funext A
  simp only [Clover.twice,Function.comp_apply,mirror_slide _ _ p]

lemma double_field (A : Field N) (y : r < (N d).val) (z : Local r d f) :
    double r d f (input A) = twice d (f ∘ input) (slide (Corner.jump N r d) A) := by
  let n := (N d).val-1
  have h : (N d).val = n+1 := by unfold n;omega
  have c : r ≤ n := by omega
  have k : f (input (mirrorField d (slide (Corner.jump N r d) A))) =
      f (endView r r d (input A)) := by
    rw [← end_slide h c A]
    exact z _ _ (fun _ _ i j => (Clover.end_view h c _ i j).symm)
  rw [Clover.twice,Function.comp_apply,Function.comp_apply,k,offset_slide]
  refine congrArg (· * conj (f (endView r r d (input A)))) (congrArg f (funext fun t => ?_))
  refine congrArg (input A) (Prod.ext (funext fun i => ?_) rfl)
  simp [Freeze.row,offsetRow,add_comm]

#print axioms mirror_add
#print axioms mirror_slide
#print axioms twice_move
#print axioms double_field

end YMCS.Marked.Corner.Dominance
