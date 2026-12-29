import TrackSigned
/-!
# Restore the spatial face factors in the time-sliced gauge integral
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

def weighted (β : ℝ) (j : ℕ) (M : Links N → Mat J) (x : Links N) :=
  (area β j x : ℂ) • M x

omit [Fintype J] in
lemma weighted_cont (β : ℝ) (j : ℕ) (b : Continuous M) :
    Continuous (weighted β j M) :=
  (Complex.continuous_ofReal.comp (area_cont β j)).smul b

omit [Fintype J] in
lemma weighted_pos (p : 0 ≤ β) (j : ℕ) (b : ∀ x, (M x).PosSemidef) (x) :
    (weighted β j M x).PosSemidef :=
  (b x).smul (Complex.zero_le_real.mpr (area_pos p j x).le)

theorem slice_eq (β : ℝ) (j : ℕ) (q : Rotation _ _ ρ) (b : ∀ i, Continuous (B i)) :
    short e β j ρ B =
    sumLoop (upright N) (sides N) (Bridge.rotate src dst) (bond β j) ρ
      (fun i => weighted β j (B i)) := by
  let Y (a : Ribbon N n) := kernel (Bridge.rotate src dst) (bond β j) a.1 a.2 *
    paths ρ (fun i => weighted β j (B i)) a
  have y : Continuous Y :=
    (kernel_cont (rotate_continuous _ _) (bond_continuous β j)).mul
      (paths_cont q (fun i => weighted_cont β j (b i)))
  have z : MeasurePreserving (grouping e) (prior N) (law N n) := split_law e
  have h := z.integral_comp' Y
  rw [integral_prod _ (y.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (polynomial β j U : ℂ) * full e ρ B U = Y (slices e U)
  simp only [full,Y,paths,weighted,kernel,slices,all_faces e,prod_mul_distrib,tile,
    mul_smul_comm,product_smul,trace_smul,smul_eq_mul,mul_assoc]

#print axioms weighted_pos
#print axioms slice_eq

end Track
end YMCS.Torus.WilsonLoop.Time
