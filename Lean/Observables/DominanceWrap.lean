import DominanceSlide

/-!
# The translated local octet is the signed octet on every large torus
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

def cornerSite (N : Shape) (r : ℕ) :=
  Corner.jump N r 0 + Corner.jump N r 1 + Corner.jump N r 2

def mirrors (F : Field N → ℂ) := twice 2 (twice 1 (twice 0 F))

lemma double_eq (z : With d r f) (y : r < (N d).val) :
    double r d f ∘ input = twice d (f ∘ input) ∘ slide (Corner.jump N r d) :=
  funext fun A => double_field A y z.2

lemma oct_eq (h : ∀ d, With d r f) (w : ∀ d, r < (N d).val) :
    oct r f ∘ input = mirrors (f ∘ input) ∘ slide (cornerSite N r) := by
  have a := sidewise (h 2) (show (0:Axis) ≠ 2 by decide) r
  have b := sidewise a (show (1:Axis) ≠ 2 by decide) r
  have c := sidewise (h 1) (show (0:Axis) ≠ 1 by decide) r
  have e : Corner.jump N r 0 1 = 0 := by simp [Corner.jump]
  have v : Corner.jump N r 0 2 = 0 := by simp [Corner.jump]
  have u : Corner.jump N r 1 2 = 0 := by simp [Corner.jump]
  rw [oct,double_eq b (w 2),double_eq c (w 1),double_eq (h 0) (w 0),
    twice_move _ _ e,twice_move _ _ u,twice_move _ _ v]
  funext A
  simp only [Function.comp_apply,Shell.LocalPhase.slide_twice,mirrors,cornerSite,add_assoc]

theorem signed_octet (h : ∀ d, With d r f) (w : ∀ d, r < (N d).val) (β : ℝ) (l : ℕ) :
    signed β l N (oct r f) = expectation β l (mirrors (f ∘ input) (N:=N)) := by
  have p := (oct_squared h).supported.cont
  rw [signed,same_expectation (slide_law (-cornerSite N r)) (fun U => density_slide _ U β l)
    _ (p.comp input_cont),oct_eq h w]
  refine congrArg (expectation β (l:ℤ)) (funext fun A => ?_)
  simp only [Function.comp_apply,Shell.LocalPhase.slide_twice,add_neg_cancel]
  have b : slide (0:Site N) A = A := by
    funext z
    change A (z.1+0,z.2) = A z
    rw [add_zero]
  rw [b]

#print axioms double_eq
#print axioms oct_eq
#print axioms signed_octet

end YMCS.Marked.Corner.Dominance
