import FreezeSpectrum

/-!
# One linear combination misses the entire low-energy square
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

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

def squareBlock (r : ℕ) (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J)
    (x : Fin r × Fin r) := Cutoff.block V A (x.1,x.2)

lemma square_combine (W : Fin m → WilsonSlice.Mat V.J) (r : ℕ) (c₀ : Fin m → ℂ) :
    squareBlock r V (Padding.combine W c₀) = ∑ i, c₀ i • squareBlock r V (W i) := by
  funext i
  simp only [squareBlock,Cutoff.block,Finset.sum_apply,Pi.smul_apply]
  split
  · split
    · simp only [Cutoff.rotate,Padding.combine,Matrix.mul_sum,Matrix.sum_mul,
        mul_smul_comm,smul_mul_assoc,Matrix.sum_apply,Matrix.smul_apply]
    simp
  simp

theorem escape (W : Fin m → WilsonSlice.Mat V.J) (b : r^2 < m) :
    ∃ c₀ : Fin m → ℂ, ‖c₀‖ = 1 ∧ squareBlock r V (Padding.combine W c₀) = 0 := by
  let F := fun j => squareBlock r V (W j)
  have t : ¬ LinearIndependent ℂ F := by
    intro a
    have g := a.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at g
    exact b.not_ge (by simpa [sq] using g)
  obtain ⟨z,y,i,h⟩ := Fintype.not_linearIndependent_iff.mp t
  have w : z ≠ 0 := fun e => h (congrFun e _)
  let x := (↑‖z‖:ℂ)⁻¹
  refine ⟨x • z,norm_smul_inv_norm (𝕜:=ℂ) w,?_⟩
  rw [square_combine]
  have v := (congrArg (x • ·) y).trans (smul_zero _)
  simp only [Finset.smul_sum,smul_smul] at v
  simpa only [Pi.smul_apply,smul_eq_mul] using v

lemma price_off (z : squareBlock r V A = 0) (i j : ℕ)
    (p : Cutoff.block V A (j,i) ≠ 0) :
    Cutoff.raw V i * Cutoff.raw V j ≤ Cutoff.raw V 0 * Cutoff.raw V r := by
  by_cases h : i < r
  · have a : r ≤ j := le_of_not_gt fun e => p (congrFun z (⟨j,e⟩,⟨i,h⟩))
    exact mul_le_mul (ordered V (Nat.zero_le i)) (ordered V a) (raw_nn ..) (raw_nn ..)
  rw [mul_comm (Cutoff.raw V i)]
  exact mul_le_mul (ordered V (Nat.zero_le j)) (ordered V (le_of_not_gt h)) (raw_nn ..) (raw_nn ..)

#print axioms square_combine
#print axioms escape
#print axioms price_off

end YMCS.Marked.Corner.Freeze
