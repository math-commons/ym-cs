import PushFlat

/-!
# A comparison in the unrestricted normalization at every step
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

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}


lemma PricedField.probe (h : PricedField b g) (I : Laws M) : ‖I.probe g‖ ≤ b*I.mass := by
  rw [Laws.mass,← integral_const_mul]
  apply norm_integral_le_of_norm_le (I.ia.norm.const_mul b)
  filter_upwards with V
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.2 V) (norm_nonneg _)

lemma PricedField.replace (h : PricedField b g) (I J : Laws M) :
    ‖I.probe g - J.probe g‖ ≤ b*(I.sub J).mass := by
  rw [Laws.probe,Laws.probe,← integral_sub (h.integral I) (h.integral J)]
  simpa only [Laws.probe,Laws.sub,mul_sub] using h.probe (I.sub J)

lemma PricedField.terminal (h : PricedField b g) (a : 0 ≤ b)
    (r : GridReceipt p γ ξ A₀ C ρ i F W₀ I J) (z : 0 < ρ) :
    ‖I.normalizedProbe g‖ ≤ b * (1+exp (massPrice p A₀ C F M)) := by
  have q := r.paid
  rw [Laws.normalizedProbe,norm_div]
  apply (div_le_div_of_nonneg_right (h.probe I) r.weight.1.le).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ a
  apply (div_le_div_of_nonneg_right (replace_mass I J) r.weight.1.le).trans
  rw [add_div,← r.weight.2,← r.weight.2]
  exact add_le_add (q.error.trans (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (div_nonneg (reduced_pos l z).le (by norm_num)) r.pos.le))))
    q.mass

lemma FiberGap.replace (h : FiberGap Q s r δ J₀ f g) (hs : 0 ≤ s) (a : 0 ≤ b)
    (u : 0 ≤ δ) (v : PricedField b f) (w : PricedField b g) (I : Laws (Cells.fine l M)) :
    ‖I.probe f - (I.out (Comparison.Cut.whole l M) hs).probe g‖ ≤
      b * (I.sub J₀).mass +
      (b * (Q.fail hs).variation J₀ + (δ * (J₀.out Q hs).mass + 2*b*
      (Test.back (Comparison.Cut.whole l M) hs (Forest.exterior M r)).variation J₀) +
      b * ((I.out (Comparison.Cut.whole l M) hs).sub (J₀.out Q hs)).mass) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J₀.probe f) _).trans
    (add_le_add (v.replace I J₀) ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((J₀.out Q hs).probe g) _).trans
    (add_le_add (h.step hs a u v w) ?_)
  rw [norm_sub_rev]
  exact w.replace _ _

lemma FiberGap.normalized (hs : 0 ≤ s)
    (prev : GridReceipt p γ ξ A₀ C ρ i β W₀ I₀ J₀)
    (next : GridReceipt p γ ξ A₀ C ρ (i+1) F W₀
      (I₀.out (Comparison.Cut.whole l M) hs) (J₀.out Q hs))
    (loss : EdgeToll p ρ i β J₀ Q hs) (y : F ≤ β) (z : 0 < ρ)
    (h : FiberGap Q s p.r₀ δ J₀ f g) (a : 0 ≤ b)
    (u : 0 ≤ δ) (v : PricedField b f) (w : PricedField b g) :
    ‖I₀.normalizedProbe f - (I₀.out (Comparison.Cut.whole l M) hs).normalizedProbe g‖ ≤
      5*b*exp (-(reduced l ρ/8*F)) + δ*exp (massPrice p A₀ C F M) := by
  have t : (I₀.out (Comparison.Cut.whole l M) hs).trace = I₀.trace :=
    Comparison.Cut.exact hs I₀.ia
  rw [Laws.normalizedProbe,Laws.normalizedProbe,t,← sub_div,norm_div]
  apply (div_le_div_of_nonneg_right (h.replace hs a u v w I₀) prev.weight.1.le).trans
  have e : exp (-(reduced l ρ/8*β)) ≤ exp (-(reduced l ρ/8*F)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left y
      (div_nonneg (reduced_pos l z).le (by norm_num))))
  have m := next.paid.mass
  have r := next.paid.error
  rw [next.weight.2,t] at m r
  simp only [add_div,mul_div_assoc b,mul_div_assoc δ,mul_div_assoc (2*b)]
  rw [← prev.weight.2 (I₀.sub J₀).mass,← prev.weight.2 ((Q.fail hs).variation J₀),
    ← prev.weight.2 ((Test.back (Comparison.Cut.whole l M) hs (Forest.exterior M p.r₀)).variation J₀)]
  have o := add_le_add (mul_le_mul_of_nonneg_left (prev.paid.error.trans e) a)
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (loss.rejected.trans e) a)
      (add_le_add (mul_le_mul_of_nonneg_left m u)
        (mul_le_mul_of_nonneg_left (loss.outside.trans e) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) a))))
      (mul_le_mul_of_nonneg_left r a))
  exact o.trans_eq (by ring)

#print axioms PricedField.probe
#print axioms PricedField.replace
#print axioms PricedField.terminal
#print axioms FiberGap.replace
#print axioms FiberGap.normalized

end YMCS.Marked.XJ.Match.Compatible
