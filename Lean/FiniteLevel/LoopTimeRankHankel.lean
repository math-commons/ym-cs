import LoopTimeRankLag
/-!
# Reflection interpolation of the mixed Gram forms, including complex coefficients
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

open Corridor
variable (C : Family) (l : ℕ) (i : Index) (W : Fin m → Chain u)

def Fits (C : Family) (i : Index) (W : Fin m → Chain u) (l : ℕ) :=
  ∀ x (d : ℤ), 0 ≤ d → d ≤ 1+((i.1:ℤ)+2)*Bath.step i.2 →
    Safe (tr d ((W x).fn C l i))

lemma hankel (hot : Hot i) (p : Fits C i W l) (k : ℕ) (q : k+2 ≤ 2*i.1) :
    LinkRP.formPositive (fun x y : Fin 2 × Fin m =>
      cells C l i W (k+x.1.val+y.1.val) x.2 y.2) := by
  let F (j : Fin 2 × Fin m) := tr ((j.1.val:ℤ)*Bath.step i.2) ((W j.2).fn C l i)
  have b (j : Fin 2 × Fin m) : Safe (tr (lag i k/2) (F j)) := by
    unfold F
    rw [tr_tr]
    exact p _ _ (bounds i k q j.1).1 (bounds i k q j.1).2
  have z := Chains.delayed l F (lag i k) hot
    (fun j => tr_cont _ ((W j.2).continuous C l i)) b
  have d (x y : Fin 2 × Fin m) : site l i (F y) (tr (lag i k) (F x)) =
      cells C l i W (k+x.1.val+y.1.val) x.2 y.2 := by
    unfold F cells
    rw [tr_tr,Chains.site_shift _ _ _ ((W y.2).continuous C l i) ((W x.2).continuous C l i)]
    unfold lag
    push_cast
    ring_nf
  simp_rw [d] at z
  exact z

lemma tilt (hot : Hot i) (p : Fits C i W l) (z : Fin m → ℂ)
    (ρ : ℝ) (k : ℕ) (q : k+2 ≤ 2*i.1) :
    let g := values C l i W z
    2 * ρ * g (k+1) ≤ ρ^2 * g k + g (k+2) := by
  have h := InfiniteBox.compress_form _ (hankel C l i W hot p k q) z
  have d := InfiniteBox.two_scalars _ h ρ 1
  let g := values C l i W z
  change ρ * 1 * (g (k+1) + g (k+1)) ≤ ρ^2 * g k + 1^2 * g (k+2) at d
  dsimp only
  simp only [one_pow,one_mul,mul_one] at d
  change 2 * ρ * g (k+1) ≤ ρ^2 * g k + g (k+2)
  linarith only [d]

end Rank
end Mixed

#print axioms Mixed.Rank.hankel
#print axioms Mixed.Rank.tilt

end YMCS.Torus.WilsonLoop.Time
