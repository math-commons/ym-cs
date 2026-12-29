import CircuitTables

/-!
# Real linear combinations of whole-period transfer powers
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

structure Mask (Δ : Type) where
  t : Δ → ℕ
  w : Δ → ℝ

def Mask.sq (f : Mask Δ) : Mask (Δ × Δ) :=
  ⟨fun i => f.t i.1 + f.t i.2, fun i => f.w i.1 * f.w i.2⟩

def Mask.pay (f : Mask Δ) (ρ : ℝ) : Mask Δ :=
  ⟨f.t,fun i => f.w i * ρ^f.t i⟩

structure Mask.Valid (f : Mask Δ) (k : ℕ) : Prop where
  high : ∀ i, k < f.t i
  below : ∀ i j k, f.t i < f.t j + f.t k

def Mask.value (f : Mask Δ) (x : ℝ) := ∑ i, f.w i * x ^ f.t i

def Mask.test (f : Mask Δ) (u : ℕ → ℂ) := ∑ i, (f.w i:ℂ) * u (f.t i)

omit [Fintype Δ] in
lemma Mask.pay_sq (f : Mask Δ) (ρ : ℝ) : (f.pay ρ).sq = f.sq.pay ρ := by
  simp only [pay,sq,pow_add]
  congr 1
  funext
  ring

omit [Fintype Δ] in
lemma Mask.Valid.pay {f : Mask Δ} {k : ℕ} (v : f.Valid k) (ρ : ℝ) : (f.pay ρ).Valid k :=
  ⟨v.high,v.below⟩

omit [Fintype Δ] in
lemma Mask.Valid.longer {f : Mask Δ} {k : ℕ} (v : f.Valid k) (i : Δ × Δ) :
    k < f.sq.t i :=
  (v.high i.1).trans_le (Nat.le_add_right _ _)

omit [Fintype Δ] in
lemma Mask.Valid.compare {f : Mask Δ} {k : ℕ} (v : f.Valid k)
    (i : (Δ × Δ) × (Δ × Δ)) (j : Δ × Δ) : f.sq.t j < f.sq.sq.t i :=
  Nat.add_lt_add (v.below j.1 i.1.1 i.1.2) (v.below j.2 i.2.1 i.2.2)

lemma Mask.value_sq (f : Mask Δ) (x : ℝ) : f.sq.value x = f.value x ^ 2 := by
  simp only [value,sq,Fintype.sum_prod_type,pow_add,pow_two,sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma Mask.pay_test (f : Mask Δ) (ρ : ℝ) (u : ℕ → ℂ) :
    (f.pay ρ).test u = f.test (fun t => (↑(ρ^t):ℂ) * u t) := by
  simp only [test,pay,Complex.ofReal_mul,mul_assoc]

#print axioms Mask.pay_sq
#print axioms Mask.Valid.pay
#print axioms Mask.Valid.longer
#print axioms Mask.Valid.compare
#print axioms Mask.value_sq
#print axioms Mask.pay_test

end YMCS.Marked.Corner.FrozenRank
