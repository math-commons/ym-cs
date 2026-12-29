import FilterRoots

/-!
# Interpolation at a single positive rate with arbitrary separation margins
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

def Mask.Selects (P : Mask Δ) (S : Finset ℝ) (x : ℝ) :=
  ∀ y ∈ S, P.value y = if y=x then 1 else 0

lemma Mask.Selects.sq (a : P₀.Selects S₀ x₀) : P₀.sq.Selects S₀ x₀ := by
  intro y q
  rw [Mask.value_sq,a y q]
  split <;> norm_num

theorem Mask.select (k : ℕ) (S : Finset ℝ) (h : 0 < x₀) :
    ∃ (Δ : Type) (_ : Fintype Δ) (P : Mask Δ), P.Valid k ∧ P.Selects S x₀ := by
  obtain ⟨Δ,w,P,p⟩ := Mask.roots (S.erase x₀)
  obtain ⟨b,g⟩ := P.height k
  have v : P.value x₀ ≠ 0 := by
    rw [p]
    exact prod_ne_zero_iff.mpr fun i y => sub_ne_zero.mpr (Ne.symm (mem_erase.mp y).1)
  refine ⟨Δ,w,P.raise b (x₀^b*P.value x₀)⁻¹,g _,fun y q => ?_⟩
  rw [raise_value]
  split
  · subst y
    rw [mul_assoc,inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ h.ne') v)]
  rename_i e
  rw [p y,prod_eq_zero (mem_erase.mpr ⟨e,q⟩) (sub_self _),mul_zero]

def Mask.Picks (P : Mask Δ) (S : Finset ℝ) (x z : ℝ) :=
  ∀ y ∈ S, P.value (y^z) = if y=x then 1 else 0

lemma Mask.Picks.sq (a : P₀.Picks S₀ x₀ z₀) : P₀.sq.Picks S₀ x₀ z₀ := by
  intro y q
  rw [Mask.value_sq,a y q]
  split <;> norm_num

theorem Mask.pick (k : ℕ) (u : ∀ y ∈ S₀, 0 < y) (b : x₀ ∈ S₀) (s : 0 < z₀) :
    ∃ (Δ : Type) (_ : Fintype Δ) (P : Mask Δ), P.Valid k ∧ P.Picks S₀ x₀ z₀ := by
  obtain ⟨Δ,w,P,v,a⟩ := Mask.select k (S₀.image fun x => x^z₀) (Real.rpow_pos_of_pos (u _ b) z₀)
  refine ⟨Δ,w,P,v,fun y p => ?_⟩
  have e : y^z₀ = x₀^z₀ ↔ y = x₀ :=
    Real.rpow_left_inj (u _ p).le (u _ b).le s.ne'
  rw [a _ (mem_image_of_mem _ p)]
  simp only [e]

#print axioms Mask.Selects.sq
#print axioms Mask.select
#print axioms Mask.Picks.sq
#print axioms Mask.pick

end YMCS.Marked.Corner.FrozenRank
