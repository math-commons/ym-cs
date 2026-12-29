import WatchAverage
/-!
# Scalar observations factor out of the enlarged transfer circle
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {X G : Type} {n : ℕ}

def watch (f : Fin n → X → ℂ) (x : Fin n → X) := ∏ i, f i (x i)

lemma watch_cont [TopologicalSpace X] {f : Fin n → X → ℂ} (h : ∀ i, Continuous (f i)) :
    Continuous (watch f) :=
  continuous_finsetProd _ (fun i _ => (h i).comp (continuous_apply i))

lemma watch_le {f : Fin n → X → ℂ} (h : ∀ i x, ‖f i x‖ ≤ 1) (x : Fin n → X) :
    ‖watch f x‖ ≤ 1 := by
  rw [watch,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => h i _)

variable [DecidableEq I]

lemma distribute (c : Fin n → ℂ) (T : Fin n → Mat I) :
    rprod (fun i => c i • T i) = (∏ i, c i) • rprod T := by
  induction n with
  | zero => simp [rprod_zero]
  | succ n ih =>
    rw [rprod_cons,rprod_cons,ih (fun i => c i.succ) (fun i => T i.succ),
      Fin.prod_univ_succ,mul_smul_comm,smul_mul_assoc,mul_smul]

variable [Group X] [Group G]
def marked (Q : X × G → Matrix I J ℂ) (f : Fin (n+1) → X → ℂ) (g : G)
    (z : Fin (n+1) → X × G) :=
  piece Q (f 0) g (z 0) *
    rprod (fun i : Fin n => piece Q (f i.succ) 1 (z i.succ))

lemma separate (Q : X × G → Matrix I J ℂ) (f : Fin (n+1) → X → ℂ) (g : G)
    (z : Fin (n+1) → X × G) :
    marked Q f g z = watch f (fun i => (z i).1) • circle 1 (up X G) Q g z := by
  rw [marked,circle,watch,Fin.prod_univ_succ]
  simp only [piece,Matrix.one_mul,Matrix.mul_one]
  rw [distribute,smul_mul_assoc,mul_smul_comm,mul_smul]

#print axioms watch_cont
#print axioms watch_le
#print axioms distribute
#print axioms separate

end Watch
end YMCS.Torus.WilsonLoop.Time
