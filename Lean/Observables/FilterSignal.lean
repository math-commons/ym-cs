import FilterSelect

/-!
# Isolating one coefficient in both the marginal and the joint table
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

def signal (S : Finset ℝ) (z : ℝ) (w : ℝ → ℂ) (t : ℕ) :=
  ∑ y ∈ S, (↑((y^z)^t):ℂ) * w y

lemma Mask.Picks.single (p : P₀.Picks S₀ x₀ z₀) (u : x₀ ∈ S₀) (w : ℝ → ℂ) :
    P₀.test (signal S₀ z₀ w) = w x₀ := by
  simp only [test,signal,mul_sum]
  rw [sum_comm]
  have q (y) (e : y ∈ S₀) :
      ∑ i, (P₀.w i:ℂ) * ((↑((y^z₀)^P₀.t i):ℂ)*w y) = if y=x₀ then w y else 0 := by
    simp only [← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum]
    change ↑(P₀.value (y^z₀)) * w y = _
    rw [p y e]
    split <;> simp
  rw [sum_congr rfl q]
  simp [u]

lemma Mask.Picks.pair (p : P₀.Picks S₀ x₀ z₀) (q : Q₀.Picks S₀ x₀ z₀)
    (u : x₀ ∈ S₀) (w : ℝ → ℂ) :
    P₀.test (fun s => Q₀.test (fun t => signal S₀ z₀ w (s+t))) = w x₀ := by
  have e (s : ℕ) : Q₀.test (fun t => signal S₀ z₀ w (s+t)) =
      (↑((x₀^z₀)^s):ℂ)*w x₀ := by
    refine Eq.trans ?_ (q.single u (fun y => (↑((y^z₀)^s):ℂ)*w y))
    refine congrArg Q₀.test (funext fun t => sum_congr rfl fun y _ => ?_)
    rw [add_comm s t,pow_add,Complex.ofReal_mul,mul_assoc]
  simp only [e]
  simp only [test,← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum]
  change ↑(P₀.value (x₀^z₀)) * w x₀ = _
  rw [p x₀ u,if_pos rfl,Complex.ofReal_one,one_mul]

#print axioms Mask.Picks.single
#print axioms Mask.Picks.pair

end YMCS.Marked.Corner.FrozenRank
