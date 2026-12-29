import FilterGram

/-!
# Sewing all lengths using the same regulated gate and polynomial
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

def Mask.panel (P : Mask Δ) (a r : ℕ) (L₀ : Fin m → Input → ℂ)
    (E : Shape → (Input → ℂ) → ℂ) : Quantize.Triple m :=
  (fun i j => P.sq.sq.test (fun t => E (dim (t*a) a a) (face 2 r 0 (L₀ i) (L₀ j))),
   fun i j => P.sq.test (fun t => E (dim (t*a) a a) (face 2 r 0 (L₀ j) (L₀ i))),
   fun i j => P.sq.sq.test (fun s => P.sq.test (fun t => E (dim ((s+t)*a) a a)
     (face 2 (r+1+r) (t*a-2*(r+1)) (crossed r L₀ i) (crossed r L₀ j)))))

set_option maxHeartbeats 1200000 in
theorem Mask.gate (u₀ : P₀.Valid k₁) (v : 0 ≤ β) (l j : ℕ)
    (y : Charted 2 r L₀) (u : L₀ i₀ = fun _ => 1) (p₀ : 2*(r+1) < a) :
    FitsAll i₀ (P₀.panel a r L₀ (Corner.raw β l j)) := by
  let D := seat a a
  obtain ⟨J,g,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,w,⟨G⟩⟩ := choose_gate (Plane.model (N := D) v j h)
  choose U H X using fun i => realize (N:=D) (p:=v) (h:=h) G (y.cont i) r
  have y₀ (p : ℕ) (b : k₁ < p) : 2*(r+1) < p*a :=
    p₀.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have A (i k t) (b : k₁ < t) : markedTrace (G.heat (sides D)) (U i) (U k) (t*a-2*(r+1)) 0 =
      Corner.raw β l j (dim (t*a) a a) (face 2 r 0 (L₀ i) (L₀ k)) := by
    have e := y₀ _ b
    exact measure (N:=dim (t*a) a a) (p:=v) (h:=h) (G:=G) (s:=0)
      (Chart.height a a (by omega)) (by omega : 0 < t*a-2*(r+1))
      (by omega) (y.2 i) (y.2 k) (H i) (H k)
  have B (i : Pairs m) := FrozenRank.product (y.2 i.1) (y.2 i.2) (H i.1) (H i.2)
  have C (i k : Pairs m) (s t) (u : k₁ < s) (z : k₁ < t) : markedTrace (G.heat (sides D))
      (U i.1 * (U i.2)ᴴ) (U k.1 * (U k.2)ᴴ) (s*a-2*(r+1)) (t*a-2*(r+1)) =
      Corner.raw β l j (dim ((s+t)*a) a a)
        (face 2 (r+1+r) (t*a-2*(r+1)) (crossed r L₀ i) (crossed r L₀ k)) := by
    have e := y₀ _ u
    have e' := y₀ _ z
    exact measure (N:=dim ((s+t)*a) a a) (p:=v) (h:=h) (G:=G) (s:=t*a-2*(r+1))
      (Chart.height a a (by rw [add_mul];omega)) (by omega : 0 < s*a-2*(r+1))
      (by rw [add_mul];omega) (retained y i).2 (retained y k).2 (B i) (B k)
  have z (i : (Δ × Δ) × (Δ × Δ)) : k₁ < P₀.sq.sq.t i :=
    (u₀.longer i.1).trans_le (Nat.le_add_right _ _)
  have x := P₀.rule (W:=U) (i₀:=i₀) (a:=a) (b:=r+1) G.positive.isHermitian
    (fun i => by have := y₀ _ (u₀.high i);omega) (X i₀ u)
  simp only [Mask.test] at x
  simp_rw [fun i k t => A i k _ (z t),fun i k t => A i k _ (u₀.longer t),
    fun i k s t => C i k _ _ (z s) (u₀.longer t)] at x
  exact x

#print axioms Mask.gate

end YMCS.Marked.Corner.FrozenRank
