import FilterPrice

/-!
# Build finite filters supported on arbitrarily high powers
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.FrozenRank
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


open Freeze
open Quantize (Fits Pairs Table)
open CrossTrace (Grid)
open Stress (bareList)
open Five.Exterior.Slab.AlongTime
variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}
variable {L₀ : Fin m → Input → ℂ} {i₀ : Fin m}

variable {T : WilsonSlice.Mat I} {W : Fin m → WilsonSlice.Mat I}

open InfiniteBox.Frozen (frontAt moreAt)
variable {Δ Γ : Type} [Fintype Δ] [Fintype Γ] {ρ : ℝ}

variable {P₀ : Mask Δ} {Q₀ : Mask Γ}
variable {k₁ : ℕ}

variable {S₀ : Finset ℝ} {x₀ y₀ z₀ : ℝ}

def Mask.factor (P : Mask Δ) (y : ℝ) : Mask (Δ ⊕ Δ) :=
  ⟨Sum.elim (fun i => P.t i+1) P.t,Sum.elim P.w (fun i => -y*P.w i)⟩

lemma Mask.factor_value (P : Mask Δ) (x y : ℝ) :
    (P.factor y).value x = (x-y)*P.value x := by
  simp only [factor,value,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    ← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem Mask.roots (S : Finset ℝ) :
    ∃ (Δ : Type) (_ : Fintype Δ) (P : Mask Δ), ∀ x, P.value x = ∏ y ∈ S, (x-y) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,⟨fun _ => 0,fun _ => 1⟩,fun x => by simp [value]⟩
  | @insert y S h ih =>
    obtain ⟨Δ,w,P,p⟩ := ih
    exact ⟨_,inferInstance,P.factor y,fun x => by rw [factor_value,p,prod_insert h]⟩

def Mask.raise (P : Mask Δ) (k : ℕ) (u : ℝ) : Mask Δ :=
  ⟨fun i => k+P.t i,fun i => u*P.w i⟩

lemma Mask.raise_value (P : Mask Δ) (k : ℕ) (x u : ℝ) :
    (P.raise k u).value x = (u*x^k)*P.value x := by
  simp only [raise,value,mul_sum,pow_add]
  exact sum_congr rfl fun i _ => by ring

theorem Mask.height (P : Mask Δ) (k : ℕ) :
    ∃ b, ∀ u, (P.raise b u).Valid k := by
  let b := k+univ.sup P.t + 1
  have p : k < b := by unfold b;omega
  have q (i) : P.t i < b :=
    (le_sup (f:=P.t) (mem_univ i)).trans_lt (by unfold b;omega)
  refine ⟨b,fun u => ⟨fun i => ?_,fun i j s => ?_⟩⟩
  · simp only [raise]
    omega
  simp only [raise]
  have := q i
  omega

#print axioms Mask.factor_value
#print axioms Mask.roots
#print axioms Mask.raise_value
#print axioms Mask.height

end YMCS.Marked.Corner.FrozenRank
