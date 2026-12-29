import FrozenTrial

/-!
# The three tables belong to one finite sample before removing the polynomial cutoff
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

def FitsAll (i₀ : Fin m) (a : Quantize.Triple m) := Fits i₀ a.1 a.2.1 a.2.2

set_option maxHeartbeats 1200000 in
theorem polynomial (v : 0 ≤ β) (l j : ℕ) (y : Charted 2 r L₀) (u : L₀ i₀ = fun _ => 1)
    (p₀ : 0 < n) : FitsAll i₀ (triplet r n L₀ (Corner.raw β l j)) := by
  let a := unit r n
  let b := r+1+2*n
  let D := seat a a
  obtain ⟨J,g,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,w,⟨G⟩⟩ := choose_gate (Plane.model (N := D) v j h)
  choose U H X using fun i => realize (N:=D) (p:=v) (h:=h) G (y.cont i) r
  have A (i k) : markedTrace (G.heat (sides D)) (U i) (U k) (2*b) 0 =
      Corner.raw β l j (dim (4*a) a a) (face 2 r 0 (L₀ i) (L₀ k)) := by
    have e : 0 < 4*a := by unfold a unit;omega
    exact measure (N:=dim (4*a) a a) (p:=v) (h:=h) (G:=G) (s:=0)
      (Chart.height a a e) (by unfold b;omega : 0 < 2*b)
      (by unfold a b unit;omega) (y.2 i) (y.2 k) (H i) (H k)
  have B (i k) : markedTrace (G.heat (sides D)) (U i) (U k) (2*n) 0 =
      Corner.raw β l j (dim (2*a) a a) (face 2 r 0 (L₀ i) (L₀ k)) := by
    have e : 0 < 2*a := by unfold a unit;omega
    exact measure (N:=dim (2*a) a a) (p:=v) (h:=h) (G:=G) (s:=0)
      (Chart.height a a e) (by omega : 0 < 2*n)
      (by unfold a unit;omega) (y.2 i) (y.2 k) (H i) (H k)
  have t (i : Pairs m) := product (y.2 i.1) (y.2 i.2) (H i.1) (H i.2)
  have C (i k : Pairs m) : markedTrace (G.heat (sides D))
      (U i.1 * (U i.2)ᴴ) (U k.1 * (U k.2)ᴴ) (2*b) (2*n) =
      Corner.raw β l j (dim (6*a) a a)
        (face 2 (r+1+r) (2*n) (crossed r L₀ i) (crossed r L₀ k)) := by
    have e : 0 < 6*a := by unfold a unit;omega
    exact measure (N:=dim (6*a) a a) (p:=v) (h:=h) (G:=G) (s:=2*n)
      (Chart.height a a e) (by unfold b;omega : 0 < 2*b)
      (by unfold a b unit;omega) (retained y i).2 (retained y k).2 (t i) (t k)
  have x := rule (W:=U) (i₀:=i₀) (a:=b) (b:=n) G.positive.isHermitian rfl (X i₀ u)
  simp_rw [A,B,C] at x
  exact x

#print axioms polynomial

end YMCS.Marked.Corner.FrozenRank
