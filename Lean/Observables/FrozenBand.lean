import FrozenSigned

/-!
# Reading the three lengths in the thermodynamic state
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

def short (β : ℝ) (l r : ℕ) (L₀ : Fin m → Input → ℂ) : Grid m :=
  fun i k => Freeze.pair β l 2 r 0 (L₀ i) (L₀ k)

def long (β : ℝ) (l r : ℕ) (L₀ : Fin m → Input → ℂ) : Table m :=
  fun i k => remoteValue β l 2 (r+1+r) (crossed r L₀ i) (crossed r L₀ k)

lemma side (r : ℕ) {F : ℕ → ℕ} (h : ∀ᶠ n in atTop, n ≤ F n ∧ F n ≤ 12*n) :
    Comparable atTop (unit r) (unit r) F := by
  refine ⟨12,by decide,fun j => ?_⟩
  filter_upwards [h,eventually_gt_atTop r,eventually_ge_atTop j] with i t a v
  refine ⟨i,v,?_,?_,t⟩ <;> unfold unit <;> constructor <;> omega

lemma side_mul (r : ℕ) (p : t ∈ Set.Icc (1:ℕ) 6) :
    Comparable atTop (unit r) (unit r) (fun n => t * unit r n) := by
  apply side
  filter_upwards [eventually_gt_atTop r] with i h
  refine ⟨(by unfold unit;omega : i ≤ unit r i).trans (Nat.le_mul_of_pos_left _ p.1),
    (Nat.mul_le_mul_right _ p.2).trans ?_⟩
  unfold unit
  omega

lemma end_middle (h : Thermodynamic β l m₀ μ) (y : Charted 2 r L₀) (i k : Pairs m) :
    Tendsto (fun n => middle β l r n L₀ i k) atTop (𝓝 (long β l r L₀ i k)) := by
  have g : Comparable atTop (unit r) (unit r) (fun n => 2*unit r n-1) := by
    apply side
    filter_upwards [eventually_gt_atTop r] with n u
    unfold unit
    omega
  have x : Comparable atTop (unit r) (unit r) (fun n => 2*n) :=
    side r (.of_forall fun _ => by omega)
  refine (plateau h (retained y i) (retained y k) g x).congr fun n => ?_
  unfold middle
  rw [show Freeze.ticks (r+1+r) (2*unit r n-1) (2*n) = 6*unit r n by unfold Freeze.ticks unit;omega]

theorem volume (h : Thermodynamic β l m₀ μ) (y : Charted 2 r L₀)
    (u : L₀ i₀ = fun _ => 1) :
    Fits i₀ (Quantize.rate m₀ (short β l r L₀))
      (Quantize.rate m₀ (fun i k => short β l r L₀ k i))
      (Quantize.rate m₀ (long β l r L₀)) := by
  exact Fits.pass
    (P':=fun n => front β l r n L₀) (Q':=fun n => rear β l r n L₀)
    (D':=fun n => middle β l r n L₀)
    (heat_limit h (side_mul r (by decide : 4 ∈ Set.Icc (1:ℕ) 6)))
    (heat_limit h (side_mul r (by decide : 2 ∈ Set.Icc (1:ℕ) 6)))
    (heat_limit h (side_mul r (by decide : 6 ∈ Set.Icc (1:ℕ) 6)))
    (fun i k => ((y.1 i).face (y.1 k) 2 r 0).converges h (side_mul r (by decide)))
    (fun i k => ((y.1 k).face (y.1 i) 2 r 0).converges h (side_mul r (by decide)))
    (end_middle h y) ((eventually_gt_atTop 0).mono fun _ p => priced h.nn l y u p)

#print axioms side
#print axioms side_mul
#print axioms end_middle
#print axioms volume

end YMCS.Marked.Corner.FrozenRank
