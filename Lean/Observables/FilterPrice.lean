import FilterActual

/-!
# Pay for the total period before filtering the marked traces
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

lemma Mask.pull (P : Mask Δ) (x : ℂ) (f : ℕ → ℂ) :
    x * P.test f = P.test (fun t => x*f t) := by
  simp only [test,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

lemma Mask.pay_joint (P : Mask Δ) (Q : Mask Γ) (ρ : ℝ) (f : ℕ → ℕ → ℂ) :
    (P.pay ρ).test (fun s => (Q.pay ρ).test (fun t => f s t)) =
      P.test (fun s => Q.test (fun t => (↑(ρ^(s+t)):ℂ) * f s t)) := by
  simp only [pay_test,pull,pow_add,Complex.ofReal_mul,mul_assoc]

def Mask.filters (P : Mask Δ) (β : ℝ) (l a r : ℕ) (L₀ : Fin m → Input → ℂ) :
    Quantize.Triple m :=
  (fun i j => P.sq.sq.test (fun t => (priceAt β l a (t*a):ℂ) * frontAt β l a r L₀ t i j),
   fun i j => P.sq.test (fun t => (priceAt β l a (t*a):ℂ) * frontAt β l a r L₀ t j i),
   fun i j => P.sq.sq.test (fun s => P.sq.test (fun t =>
     (priceAt β l a ((s+t)*a):ℂ) * moreAt β l a r L₀ s t i j)))

lemma Mask.pay_panel (P : Mask Δ) (v : 0 ≤ β) (l a r : ℕ) (L₀ : Fin m → Input → ℂ) :
    (P.pay (bareList l β a a 0 ^ a)⁻¹).panel a r L₀ (marked β l) =
      P.filters β l a r L₀ := by
  simp only [panel,pay_sq,filters,frontAt,moreAt,show r+1+r+1=2*(r+1) by omega]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [pay_test,ground v]
  · simp only [pay_test,ground v]
  · simp only [pay_joint,ground v]

theorem Mask.priced (u₀ : P₀.Valid k₁) (v : 0 ≤ β) (l : ℕ)
    (y : Charted 2 r L₀) (u : L₀ i₀ = fun _ => 1) (p₀ : 2*(r+1) < a) :
    FitsAll i₀ (P₀.filters β l a r L₀) := by
  rw [← pay_panel P₀ v]
  exact Mask.full (u₀.pay _) v l y u p₀

#print axioms Mask.pull
#print axioms Mask.pay_joint
#print axioms Mask.pay_panel
#print axioms Mask.priced

end YMCS.Marked.Corner.FrozenRank
