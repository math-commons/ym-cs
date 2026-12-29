import WatchAll
import TrackNormalized
import LoopTimeAuxGate
/-!
# Single vertical line with any bounded spatial histories and commuting endpoints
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

open Charge.Aux

def bareSpin (e : (N 2).val = n+1) (ρ : Line N → Mat J) (M : Links N → Mat J)
    (L R : Fin (n+1) → Mat J) (U : Field N) :=
  full e ρ (fun i X => L i * M X * R i) U

lemma remove_tests (U : Field N) :
    full e ρ (insertions L R M f) U =
      Watch.spatial e f U * bareSpin e ρ M L R U := by
  simp only [bareSpin,full,paths,slices,insertions,mul_smul_comm,product_smul,trace_smul,
    smul_eq_mul,Watch.spatial]

variable (x : Base N) {S T : Fin (n+1) → Mat (Aux.Joint N)}

def lineMean (β : ℝ) (k : ℕ) (f : Fin (n+1) → Links N → ℂ) (O : Field N → ℂ) :=
  (∫ U, (Torus.gauge β U:ℂ) * ((Watch.spatial e f U * O U) * (dirac U).det^k) ∂prior N) /
    Z N β ((k+1:ℕ):ℤ)

theorem one_line (l : ∀ i g, Commute (S i) (coupled x g))
    (r : ∀ i g, Commute (T i) (coupled x g))
    (h : ∀ i, Continuous (f i)) (v : ∀ i X, ‖f i X‖ ≤ 1)
    (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) :
    ‖lineMean e β k f (bareSpin e (coupled x) coupledWeight S T)‖ ≤
      cost S T * 6 := by
  have b : Representation e (fun U => (2 * (dirac U).det) * circuits e [x] U)
      (coupled x) coupledWeight := by
    simpa [circuits] using coupled_rep e x
  have a := normalized e l r h v d p k [x] b
  simp only [marked,remove_tests,List.length_cons,List.length_nil] at a
  norm_num [lineMean] at a ⊢
  exact a

#print axioms remove_tests
#print axioms one_line

end Track
end YMCS.Torus.WilsonLoop.Time
