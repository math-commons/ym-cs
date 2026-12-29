import FilterGate

/-!
# Pass the joint filtered measurements through the signed cutoff limit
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

lemma Mask.pass (P : Mask Δ) {g : ι → ℕ → ℂ} {f : ℕ → ℂ}
    (v : ∀ i, Tendsto (fun j => g j (P.t i)) φ (𝓝 (f (P.t i)))) :
    Tendsto (fun j => P.test (g j)) φ (𝓝 (P.test f)) :=
  tendsto_finsetSum _ fun i _ => (v i).const_mul _

set_option maxHeartbeats 1000000 in
theorem Mask.full (u₀ : P₀.Valid k₁) (v : 0 ≤ β) (l : ℕ)
    (y : Charted 2 r L₀) (u : L₀ i₀ = fun _ => 1) (p₀ : 2*(r+1) < a) :
    FitsAll i₀ (P₀.panel a r L₀ (marked β l)) := by
  let E := fun j => P₀.panel a r L₀ (Corner.raw β l j)
  refine Fits.limit (L:=atTop (α:=ℕ))
    (P':=fun j => (E j).1) (Q':=fun j => (E j).2.1) (D':=fun j => (E j).2.2)
    ?_ ?_ ?_ (.of_forall fun j => Mask.gate u₀ v l j y u p₀)
  · intro i j
    simp only [E,panel]
    apply P₀.sq.sq.pass
    intro s
    exact marked_limit v _ _ (face_cont (y.cont i) (y.cont j) _ _ _)
  · intro i j
    simp only [E,panel]
    apply P₀.sq.pass
    intro t
    exact marked_limit v _ _ (face_cont (y.cont j) (y.cont i) _ _ _)
  · intro i j
    simp only [E,panel]
    apply P₀.sq.sq.pass
    intro s
    apply P₀.sq.pass
    intro t
    exact marked_limit v _ _ (face_cont (retained y i).1.cont (retained y j).1.cont _ _ _)

#print axioms Mask.pass
#print axioms Mask.full

end YMCS.Marked.Corner.FrozenRank
