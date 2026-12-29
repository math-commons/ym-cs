import CellLaw
import CellBackward
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Plane
variable {N : Shape} {n : ℕ}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {F : AllMat (Row N) → WilsonSlice.Mat J}

def query (N : Shape) (f : Probe) : Test N :=
  ⟨fun U => f.f (input U),f.meas.comp input_cont.measurable,fun _ => f.pos _,fun _ => f.hi _⟩

def price (β : ℝ) (K : ℤ) (j : ℕ) (N : Shape) (f : Probe) :=
  raw β K j (query N f)

lemma empty_price (β : ℝ) (K : ℤ) (j : ℕ) (N : Shape) :
    price β K j N .empty = partition β K j N := rfl

lemma price_dom (p : 0 ≤ β) (f : Probe) :
    price β K j N (expand r d 1 f) ≤ price β K j N f :=
  raw_mono p K j (f := query N (expand r d 1 f)) (g := query N f)
    (fun U => dominated f (input U))

theorem evaluate (e : (N 2).val = n+1) (p : 0 ≤ β) (j : ℕ)
    (h : Copies K.natAbs F) (f : Probe) (g : Ribbon N n → ℝ)
    (q : ∀ U, g (slices e U) = f.f (input U)) :
    (∫ a, g a • (model p j h).walk a.1 a.2 ∂law N n) = (price β K j N f : ℂ) := by
  rw [price,original e p j K h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have u := q (assemble e a)
  rw [restore] at u
  simp only [query,u,Complex.real_smul,mul_comm]

end Chart

end Bridge

end
end YMCS.Torus
