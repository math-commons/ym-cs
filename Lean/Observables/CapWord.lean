import CapDensity

/-!
# Removing the discarded mass in a fully centered clover product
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


def centeredProbe (A : Locations n) (P : Fin n → Label) (I : Laws M) (U : Field M) :=
  ∏ i, (fieldAt M A P i U - I.normalizedProbe (fieldAt M A P i))

lemma center_ct (A : Locations n) (P : Fin n → Label) (I : Laws M) :
    Continuous (centeredProbe A P I) :=
  continuous_finsetProd _ fun _ _ => (Y_continuous 1 _ _).sub continuous_const

lemma center_factor (e : ‖unitDensity I‖ ≤ 6*exp x) (p : 0 ≤ x)
    (A : Locations n) (P : Fin n → Label) (U : Field M) (i : Fin n) :
    ‖fieldAt M A P i U - I.normalizedProbe (fieldAt M A P i)‖ ≤ 32*exp x := by
  refine (norm_sub_le _ _).trans ((add_le_add (field_cap M A P i U)
    (probe_cap I _ (field_cap M A P i))).trans ?_)
  linarith only [e,one_le_exp p]

lemma center_move (e : ‖unitDensity I‖ ≤ 6*exp x) (q : ‖unitDensity J‖ ≤ 6*exp x)
    (p : 0 ≤ x) (A : Locations n) (P : Fin n → Label) :
    ‖I.normalizedProbe (centeredProbe A P I) - J.normalizedProbe (centeredProbe A P J)‖ ≤
      (32*exp x)^n * (1+n*(6*exp x)) * ‖unitDensity I - unitDensity J‖ := by
  let B := 32*exp x
  let D := ‖unitDensity I - unitDensity J‖
  have d : 0 ≤ D := norm_nonneg _
  have r : 0 ≤ B := by unfold B; positivity
  have t (U : Field M) : ‖centeredProbe A P I U‖ ≤ B^n := by
    rw [centeredProbe,norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => center_factor e p A P U i)).trans_eq (by simp [B])
  have w (U : Field M) :
      ‖centeredProbe A P I U - centeredProbe A P J U‖ ≤ n*B^n*D := by
    refine le_trans (move_factors univ r d (center_factor e p A P U)
      (center_factor q p A P U) ?_) (by simp)
    intro i
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact (probe_cap_diff (Y_continuous 1 _ _) (field_cap M A P i) I J).trans
      (mul_le_mul_of_nonneg_right (by unfold B;linarith only [one_le_exp p]) d)
  refine (probe_cap_move (center_ct A P I) (center_ct A P J) t w I J).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left q (by positivity))).trans_eq ?_)
  unfold B D
  ring

def wordCost (n : ℕ) (F x y : ℝ) :=
  (4*(F/4)^4)^n * ((32*exp x)^n * (1+n*(6*exp x)) * (14*exp (x-8*y)))

theorem cap_word (h : CapBudget I J y) {K : Laws M} (m : CapBudget I K x)
    (p : 5 ≤ x) (w : 5 ≤ y) (z : 0 < F) (A : Locations n) (P : Fin n → Label) :
    J.trace ≠ 0 ∧ ‖word A P F I - word A P F J‖ ≤ wordCost n F x y := by
  obtain ⟨q,u,v,d⟩ := cap_pair h w p m
  refine ⟨q,?_⟩
  rw [word,word,← mul_sub,norm_mul,norm_pow,norm_mul,norm_pow,norm_div,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg z.le]
  exact mul_le_mul_of_nonneg_left ((center_move u v (by linarith) A P).trans
    (mul_le_mul_of_nonneg_left d (by positivity))) (by positivity)

lemma word_price (n : ℕ) (F x : ℝ) (p : 0 ≤ x) :
    wordCost n F x ((n+1)*x) ≤
      ((4/4^4)^n*32^n*(1+n*6)*14)*(F^(4*n)*exp (-x))*exp (-((n+1)*x)) := by
  have a : 1+n*(6*exp x) ≤ (1+n*6)*exp x := by linarith only [one_le_exp p]
  have b : exp ((n:ℝ)*x + x + (x-8*((n+1)*x))) ≤ exp (-x) * exp (-((n+1)*x)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p]
  unfold wordCost
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)) (by positivity)) ?_
  rw [mul_pow (32:ℝ),← exp_nat_mul]
  rw [exp_add,exp_add] at b
  convert mul_le_mul_of_nonneg_left b (show 0 ≤ (4*(F/4)^4)^n*32^n*(1+n*6)*14 by positivity)
    using 1 <;> simp only [show 4*(F/4)^4 = (4/4^4)*F^4 by ring,
      mul_pow (4/4^4:ℝ),pow_mul] <;> ring

lemma word_decay (n : ℕ) (p : 0 < B) :
    ∀ᶠ F : ℝ in atTop, wordCost n F (B*F) ((n+1)*(B*F)) ≤ exp (-((n+1)*(B*F))) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4*n:ℕ):ℝ) B p).const_mul
    ((4/4^4)^n*32^n*(1+(n:ℝ)*6)*14)
  simp only [rpow_natCast,neg_mul,mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (0:ℝ)] with F a q
  exact (word_price n F (B*F) (mul_nonneg p.le q)).trans (mul_le_of_le_one_left (exp_pos _).le a)

#print axioms center_ct
#print axioms center_factor
#print axioms center_move
#print axioms cap_word
#print axioms word_price
#print axioms word_decay

end YMCS.Marked.XJ.Match.Compatible
