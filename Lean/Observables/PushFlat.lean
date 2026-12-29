import PushWeight

/-!
# The one-step integrated comparison needs a conditional estimate only on flat outputs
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

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}


def FiberGap (Q : Comparison.Cut l M) (s r δ : ℝ) (J : Laws (Cells.fine l M))
    (f : Field (Cells.fine l M) → ℂ) (g : Field M → ℂ) :=
  ∀ V : Field M, Forest.flat r V →
    ‖markedPush Q s J f V - g V * Q.applyK s J.a V‖ ≤ δ * ‖Q.applyK s J.a V‖

lemma FiberGap.global (h : FiberGap Q s r δ J₀ f g) (hs : 0 ≤ s) (a : 0 ≤ b)
    (u : 0 ≤ δ) (p : PricedField b f) (q : PricedField b g) (V : Field M) :
    ‖markedPush Q s J₀ f V - g V * Q.applyK s J₀.a V‖ ≤
      δ * ‖Q.applyK s J₀.a V‖ + 2*b*((Forest.exterior M r).w V * absPush l M s J₀ V) := by
  have k := abs_push (Q:=Q) hs J₀ V
  by_cases x : Forest.flat r V
  · exact (h V x).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg ((Forest.exterior M r).lo _) ((norm_nonneg _).trans k))))
  rw [Forest.exterior_one V x,one_mul,two_mul,add_mul]
  refine (norm_sub_le ..).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  apply add_le_add (priced_push hs p J₀ V)
  rw [norm_mul]
  exact mul_le_mul (q.2 V) k (norm_nonneg _) a

lemma FiberGap.fibers (h : FiberGap Q s r δ J₀ f g) (hs : 0 ≤ s) (a : 0 ≤ b)
    (u : 0 ≤ δ) (p : PricedField b f) (q : PricedField b g) :
    ‖(∫ V, markedPush Q s J₀ f V ∂prior M) - (J₀.out Q hs).probe g‖ ≤
      δ * (J₀.out Q hs).mass + 2*b*
      (Test.back (Comparison.Cut.whole l M) hs (Forest.exterior M r)).variation J₀ := by
  let T := Forest.exterior M r
  have x := Q.int_apply hs (p.integral J₀)
  have y := q.integral (J₀.out Q hs)
  have v : Integrable (fun V => T.w V * absPush l M s J₀ V) (prior M) :=
    ((Comparison.Cut.whole l M).int_apply hs J₀.ia.norm).bdd_mul
      T.meas.aestronglyMeasurable (Eventually.of_forall T.bdd)
  have z := (J₀.out Q hs).ia.norm.const_mul δ
  have w := v.const_mul (2*b)
  rw [Laws.probe,markedPush,← integral_sub x y,Laws.mass,← loss_integral hs J₀ (Forest.exterior M r),
    ← integral_const_mul,← integral_const_mul,← integral_add z w]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (x.sub y).norm (z.add w)
    (fun V => h.global hs a u p q V))

theorem FiberGap.step (h : FiberGap Q s r δ J₀ f g) (hs : 0 ≤ s) (a : 0 ≤ b)
    (u : 0 ≤ δ) (p : PricedField b f) (q : PricedField b g) :
    ‖J₀.probe f - (J₀.out Q hs).probe g‖ ≤
      b * (Q.fail hs).variation J₀ + (δ * (J₀.out Q hs).mass + 2*b*
      (Test.back (Comparison.Cut.whole l M) hs (Forest.exterior M r)).variation J₀) :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (rejection_pay Q hs J₀ p) (h.fibers hs a u p q))

#print axioms FiberGap.global
#print axioms FiberGap.fibers
#print axioms FiberGap.step

end YMCS.Marked.XJ.Match.Compatible
