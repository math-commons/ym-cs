import DominanceReflect

/-!
# A positive insertion in each of the three directions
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

def oct (r : ℕ) (f : Input → ℂ) := double r 2 (double r 1 (double r 0 f))

def Squared (r : ℕ) (f : Input → ℂ) :=
  ∀ d, ∃ g, With d r g ∧ f = double r d g

lemma oct_squared (h : ∀ d, With d r f) : Squared r (oct r f) := by
  intro d
  fin_cases d
  · refine ⟨_,sidewise (sidewise (h 0) (show (1:Axis) ≠ 0 by decide) r)
      (show (2:Axis) ≠ 0 by decide) r,?_⟩
    rw [oct,double_comm (d:=1) (e:=0) (by decide),double_comm (d:=2) (e:=0) (by decide)]
    rfl
  · refine ⟨_,sidewise (sidewise (h 1) (show (0:Axis) ≠ 1 by decide) r)
      (show (2:Axis) ≠ 1 by decide) r,?_⟩
    rw [oct,double_comm (d:=2) (e:=1) (by decide)]
    rfl
  exact ⟨_,sidewise (sidewise (h 2) (show (0:Axis) ≠ 2 by decide) r)
    (show (1:Axis) ≠ 2 by decide) r,rfl⟩

lemma Squared.supported (h : Squared r f) : Supported f := by
  obtain ⟨g,z,a⟩ := h 2
  rw [a]
  exact z.1.face z.1 _ _ _

lemma Squared.turn (h : Squared r f) (P : Rigid.Order) : Squared r (rename P f) := by
  intro d
  obtain ⟨e,rfl⟩ := P.surjective d
  obtain ⟨g,z,a⟩ := h e
  exact ⟨rename P g,⟨z.1.rename _,z.2.rename _⟩,by rw [a,double_turn]⟩

lemma Squared.monotone (h : Squared r f) (p : 0 ≤ β) (l a b : ℕ) (e : 2*(r+1) < t) :
    0 ≤ reads β l f a b t ∧
    ∀ s, t ≤ s → reads β l f a b s ≤ reads β l f a b t := by
  obtain ⟨g,v,rfl⟩ := h 2
  exact double_read p l a b v e

#print axioms oct_squared
#print axioms Squared.supported
#print axioms Squared.turn
#print axioms Squared.monotone

end YMCS.Marked.Corner.Dominance
