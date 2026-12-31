import JetBands
import JetMeanJoint
import JetPairJoint

/-!
# The four surviving shells of the common source at zero background
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.BoundMarks

open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)
    (A : Fin 2 → A (TwoFields.Key l M J)) (q : Fin 2 → Site (fine l M))
open TwoFields (Key low combined whereAt joint_unit)

variable (G : TwoFields.Source l M J) {ξ : ℝ}
open YMCS.Marked.Rows

open YMCS.Curvature.Jet

variable [Countable J]


variable {n : ℕ}
def originFactors (q : Fin n → Site (fine l M)) :=
  TaylorLog.decorate lowPart (fun _ => 0) (factor s p q)

omit [Countable J] in
lemma origin_disk (q : Fin n → Site (fine l M)) (a : Letters l M J n) :
    ‖originFactors s p q a‖ ≤ 1 := by
  have f := allowance s p q a
  have le := one_le_exp_iff.mpr (mul_nonneg (rate_pos s).le (nn p q a))
  have v := (le_mul_of_one_le_right (norm_nonneg _) le).trans f
  exact (norm_mul_le _ _).trans (mul_le_one₀
    ((character (fun _ : J => 0) (by simp)).le _) (norm_nonneg _) v)

def pairBand (b : Spare P) :=
  letI : LinearOrder (Free l M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  shell (highOrder (alphabet s p A q G)) (selection (alphabet s p A q G) P
    YMCS.Marked.Rows.right tag (originFactors s p q) b volume)

theorem pair_bands (b : Spare P) (bound : TwoFields.Anchors s p ξ G)
    (t : Tuning s ξ P)
    (r : exp 8 * (∑ i, cost (toll s p (q i)) (A i)) ≤ 1)
    (h : YMCS.Curvature.Jet.Stationary (alphabet s p A q G) tag (originFactors s p q)) :
    Bands 4 (fun N => pairBelow s P p A q G b N (fun _ => 0)) (pairBand s P p A q G b) := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free l M ⊕ Fin 2) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have old := TwoFields.joint_row s p G bound t
  have row := attach_row _ _ Prod.fst P b old (small s P p A q t.radius r)
  let V := alphabet s p A q G
  let j : Fin 2 ↪ Free l M ⊕ Fin 2 := YMCS.Marked.Rows.right
  let c := selection V P j tag (originFactors s p q) b volume
  have key (N : ℕ) : pairBelow s P p A q G b N (fun _ => 0) = prefixAt (highOrder V) c N := by
    apply tsum_congr
    intro m
    simp only [c,originFactors,decorated V P j tag (factor s p q) b lowPart
      (fun _ => 0) (by simp),V,j]
  simp_rw [key]
  have y := actual_pair V P j tag (originFactors s p q) b volume triple_dim row
    (origin_disk s p q) (YMCS.Marked.Rows.support _ _ _)
  refine bands (highOrder V) c (by decide) y.summable ?_
  intro m hm
  obtain ⟨e,a⟩ := selected_order V P j tag (originFactors s p q) b volume triple_dim row h m hm
  exact ⟨by omega,a⟩

variable (A₁ : Fin 1 → AbsoluteSeries.A (TwoFields.Key l M J)) (q₁ : Fin 1 → Site (fine l M))

def meanBand (b : Spare P) :=
  letI : LinearOrder (Free l M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  shell (highOrder (alphabet s p A₁ q₁ G)) (LocalTag.series (alphabet s p A₁ q₁ G) (twice P b)
    YMCS.Marked.Rows.right tag volume 0 (originFactors s p q₁))

theorem mean_bands (b : Spare P) (bound : TwoFields.Anchors s p ξ G)
    (t : Tuning s ξ P)
    (r : exp 8 * (∑ i, cost (toll s p (q₁ i)) (A₁ i)) ≤ 1) :
    Bands 2 (fun N => meanBelow s P p A₁ q₁ G b 0 N (fun _ => 0)) (meanBand s P p G A₁ q₁ b) := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  letI : LinearOrder (Free l M ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have old := TwoFields.joint_row s p G bound t
  have row := attach_row _ _ Prod.fst P b old (small s P p A₁ q₁ t.radius r)
  let V := alphabet s p A₁ q₁ G
  let j : Fin 1 ↪ Free l M ⊕ Fin 1 := YMCS.Marked.Rows.right
  let c := LocalTag.series V (twice P b) j tag volume 0 (originFactors s p q₁)
  have key (N : ℕ) : meanBelow s P p A₁ q₁ G b 0 N (fun _ => 0) = prefixAt (highOrder V) c N := by
    apply tsum_congr
    intro m
    simp only [c,originFactors,decorated_term V (twice P b) j tag (factor s p q₁) lowPart 0
      (fun _ => 0) (by simp),V,j]
  simp_rw [key]
  have y := LinearTag.first V (twice P b) j tag (originFactors s p q₁) volume triple_dim row
    (still_open _ b) (YMCS.Marked.Rows.support _ _ _) (origin_disk s p q₁) 0
  exact bands (highOrder V) c (by decide) y.summable
    (inherited_order V P j tag (originFactors s p q₁) b row 0)

#print axioms pair_bands
#print axioms mean_bands
end YMCS.Torus.Vacuum.Slice.BoundMarks
end
