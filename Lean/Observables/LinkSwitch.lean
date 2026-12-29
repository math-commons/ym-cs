import LinkCenter

/-!
# A single deterministic difference at the retained input
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.Torus.Vacuum.Slice YMCS.Torus.Prediction Angular
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos, kernel → noiseKernel
open ProbabilityTheory
open scoped ENNReal
variable {f g : Field M → ℂ} {U : Field (Cells.fine l M)}

open YMCS.Ward.Path
variable {δ : ℝ}

open YMCS.MarkedIntegral (Bounded)
variable {φ ψ : Fin n → Field M → ℂ}


def switched (φ ψ : Fin n → Field M → ℂ) (i j : Fin n) := fun U : Field M =>
  if j < i then φ j U else if j = i then φ j U - ψ j U else ψ j U

lemma switch_bound (f : ∀ i, Bounded (φ i)) (g : ∀ i, Bounded (ψ i)) (i j : Fin n) :
    Bounded (switched φ ψ i j) := by
  unfold switched
  rcases lt_trichotomy j i with r|r|r
  · simpa only [if_pos r] using (show Bounded (fun U => φ j U) from f j)
  · subst j
    simpa only [lt_self_iff_false,if_false,if_true] using bounded_diff (f i) (g i)
  simpa only [if_neg r.ne',if_neg (not_lt.mpr r.le)] using
    (show Bounded (fun U => ψ j U) from g j)

lemma switch_center (I : Laws M) (f : ∀ i, Bounded (φ i)) (g : ∀ i, Bounded (ψ i)) (i : Fin n) :
    (fun j => centeredAt I (switched φ ψ i j)) =
      switched (fun j => centeredAt I (φ j)) (fun j => centeredAt I (ψ j)) i := by
  funext j U
  unfold switched
  rcases lt_trichotomy j i with r|r|r
  · simp only [centeredAt,if_pos r]
  · subst j
    simp only [centeredAt,lt_self_iff_false,if_false,if_true,read_sub I (f i) (g i)]
    ring
  simp only [centeredAt,if_neg r.ne',if_neg (not_lt.mpr r.le)]

lemma switch_prod (φ ψ : Fin n → Field M → ℂ) (i : Fin n) (U : Field M) :
    (∏ j, switched φ ψ i j U) =
      (∏ j ∈ front n (i.val+1), φ j U) * (∏ j ∈ back n (i.val+1), ψ j U) -
      (∏ j ∈ front n i.val, φ j U) * (∏ j ∈ back n i.val, ψ j U) := by
  have y : Disjoint (front n i.val) (back n i.val) :=
    disjoint_left.mpr fun j p q => (not_lt.mpr (mem_filter.mp q).2) (mem_filter.mp p).2
  have t : univ = front n i.val ∪ back n i.val := by
    ext j
    simp [front,back,lt_or_ge]
  have a : i ∉ front n i.val := by simp [front]
  have b : i ∉ back n (i.val+1) := by simp [back]
  have x : (∏ j ∈ front n i.val, switched φ ψ i j U) = ∏ j ∈ front n i.val, φ j U :=
    prod_congr rfl fun _ r => if_pos (mem_filter.mp r).2
  have z : (∏ j ∈ back n (i.val+1), switched φ ψ i j U) = ∏ j ∈ back n (i.val+1), ψ j U := by
    refine prod_congr rfl fun j r => ?_
    have h : i < j := (mem_filter.mp r).2
    rw [switched,if_neg (not_lt.mpr h.le),if_neg h.ne']
  rw [t,prod_union y,x,front_next,back_next,prod_insert b,prod_insert a,prod_insert b,z]
  simp only [switched,lt_self_iff_false,if_false,if_true]
  ring

lemma switch_sum (φ ψ : Fin n → Field M → ℂ) (U : Field M) :
    (∑ i, ∏ j, switched φ ψ i j U) = (∏ j, φ j U) - ∏ j, ψ j U := by
  let H (t) := (∏ j ∈ front n t, φ j U) * (∏ j ∈ back n t, ψ j U)
  simp only [switch_prod]
  rw [Fin.sum_univ_eq_sum_range (fun j => H (j+1) - H j),sum_range_sub]
  have u : front n n = univ := by ext i; simp [front]
  have v : back n n = ∅ := by ext i; simp [back,i.isLt]
  have a : front n 0 = ∅ := by ext i; simp [front]
  have b : back n 0 = univ := by ext i; simp [back]
  simp only [H,u,v,a,b,prod_empty,one_mul,mul_one]

def central (I : Laws M) (φ : Fin n → Field M → ℂ) :=
  raw I (fun j => centeredAt I (φ j)) univ

theorem switch_expectation (I : Laws M) (f : ∀ i, Bounded (φ i)) (g : ∀ i, Bounded (ψ i)) :
    (∑ i, central I (switched φ ψ i)) = central I φ - central I ψ := by
  have r (i) := bounded_diff (f i) (bounded_scalar _ (I.normalizedProbe (φ i)))
  have t (i) := bounded_diff (g i) (bounded_scalar _ (I.normalizedProbe (ψ i)))
  let F := fun i => centeredAt I (φ i)
  let G := fun i => centeredAt I (ψ i)
  have b (i) := bounded_all (switch_bound (φ:=F) (ψ:=G) r t i) univ
  simp only [central,switch_center I f g]
  unfold raw
  rw [← read_sum I univ b]
  simp only [switch_sum]
  exact read_sub I (bounded_all r _) (bounded_all t _)

#print axioms switch_bound
#print axioms switch_center
#print axioms switch_prod
#print axioms switch_sum
#print axioms switch_expectation

end YMCS.Marked.XJ.Match.Compatible
