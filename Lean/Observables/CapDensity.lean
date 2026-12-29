import MarginTest

/-!
# Two different uses of the same unmarked return estimate

One comparison bounds the normalized mass at a small exponent x.
The second can use a much larger exponent y to control the error.
The two retained paths need not coincide.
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


lemma cap_unit (p : CapBudget I J y) (q : 5 ≤ y) (g : 5 ≤ x)
    (e : ‖unitDensity I‖ ≤ 2*exp x) :
    J.trace ≠ 0 ∧ ‖unitDensity J‖ ≤ 6*exp x ∧
      ‖unitDensity I - unitDensity J‖ ≤ 14*exp (x-8*y) := by
  let z := I.trace⁻¹ * J.trace
  have f : ‖1-z‖ ≤ 2*exp (-(8*y)) := by
    have m := mass_pairing I J I.trace⁻¹ I.trace⁻¹
    rw [inv_mul_cancel₀ p.nz] at m
    exact m.trans p.first
  have r : 2*exp (-(8*y)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (8*y),q]
  have v : 1/2 ≤ ‖z‖ := by
    have d := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at d
    linarith only [d,f,r]
  have t : J.trace ≠ 0 := fun a => by simp [z,a] at v; norm_num at v
  have h : z • unitDensity J = I.trace⁻¹ • asDensity J := by
    rw [unitDensity,smul_smul]
    simp [z,t]
  have k : ‖unitDensity I - z • unitDensity J‖ ≤ 2*exp (-(8*y)) := by
    rw [h]; exact p.first
  have m : 1 ≤ exp x := one_le_exp (by linarith)
  have a : ‖unitDensity J‖ ≤ 6*exp x := by
    have d := norm_sub_norm_le (z • unitDensity J) (unitDensity I)
    rw [norm_sub_rev,norm_smul] at d
    linarith only [d,k,r,m,e,mul_le_mul_of_nonneg_right v (norm_nonneg (unitDensity J))]
  refine ⟨t,a,(norm_sub_le_norm_sub_add_norm_sub _ (z • unitDensity J) _).trans ?_⟩
  rw [show z • unitDensity J - unitDensity J = (z-1) • unitDensity J by rw [sub_smul,one_smul],
    norm_smul,norm_sub_rev z,exp_sub,div_eq_mul_inv,← exp_neg]
  linarith only [k,mul_le_mul f a (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right m (exp_pos (-(8*y))).le]

lemma cap_pair (p : CapBudget I J y) (q : 5 ≤ y) (g : 5 ≤ x)
    {K : Laws M} (u : CapBudget I K x) :
    J.trace ≠ 0 ∧ ‖unitDensity I‖ ≤ 6*exp x ∧ ‖unitDensity J‖ ≤ 6*exp x ∧
      ‖unitDensity I - unitDensity J‖ ≤ 14*exp (x-8*y) := by
  have v := u.norm g
  obtain ⟨i,j,h⟩ := cap_unit p q g v
  exact ⟨i,v.trans (by linarith [exp_pos x]),j,h⟩

variable {f g : Field M → ℂ}

lemma probe_cap_diff (m : Continuous f) (b : ∀ U, ‖f U‖ ≤ B) (I J : Laws M) :
    ‖I.normalizedProbe f - J.normalizedProbe f‖ ≤ B*‖unitDensity I - unitDensity J‖ := by
  rw [normalized_density,normalized_density]
  exact probe_continuity m.measurable b _ _

lemma probe_cap (I : Laws M) (f : Field M → ℂ) (b : ∀ U, ‖f U‖ ≤ B) :
    ‖I.normalizedProbe f‖ ≤ B*‖unitDensity I‖ := by
  rw [Laws.normalizedProbe,Laws.probe,norm_div,unitDensity,norm_smul,density_mass,norm_inv,
    div_eq_mul_inv,mul_left_comm B,mul_comm ‖I.trace‖⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Laws.mass,← integral_const_mul]
  exact norm_integral_le_of_norm_le (I.ia.norm.const_mul _) (ae_of_all _ (fun U => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (b U) (norm_nonneg _)))

lemma probe_cap_move (m : Continuous f) (q : Continuous g)
    (b : ∀ U, ‖f U‖ ≤ B) (d : ∀ U, ‖f U-g U‖ ≤ E) (I J : Laws M) :
    ‖I.normalizedProbe f - J.normalizedProbe g‖ ≤
      B*‖unitDensity I - unitDensity J‖ + E*‖unitDensity J‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J.normalizedProbe f) _).trans
    (add_le_add (probe_cap_diff m b I J) ?_)
  have w := probe_cap J (fun U => f U - g U) d
  simpa only [Laws.normalizedProbe,Laws.probe,sub_mul,integral_sub (test_int m J.ia)
    (test_int q J.ia),sub_div] using w

lemma field_cap (M : Shape) (A : Locations n) (P : Fin n → Label)
    (i : Fin n) (U : Field M) : ‖fieldAt M A P i U‖ ≤ 4 := by
  have b (f : Corners → SU) : plaquettes f ≤ 2 := by
    unfold plaquettes
    have u := sum_le_sum (s:=univ) (fun j _ => (loss_range (f j)).2)
    norm_num [Corners] at u
    linarith
  unfold fieldAt baseY
  rw [component_eq,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one),one_mul,Real.norm_eq_abs]
  exact (average_le _ _).trans ((add_le_add (b _) (b _)).trans (by norm_num))

lemma move_factors {ι : Type} (S : Finset ι) {p q : ι → ℂ}
    (v : 0 ≤ B) (d : 0 ≤ E)
    (h : ∀ i, ‖p i‖ ≤ B) (g : ∀ i, ‖q i‖ ≤ B) (z : ∀ i, ‖p i-q i‖ ≤ B*E) :
    ‖∏ i ∈ S, p i - ∏ i ∈ S, q i‖ ≤ S.card * B^S.card * E := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S w ih =>
    rw [prod_insert w,prod_insert w,card_insert_of_notMem w]
    have y : ‖∏ i ∈ S, p i‖ ≤ B^S.card := by
      rw [norm_prod]
      exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans_eq
        (prod_const _)
    rw [show p a * (∏ i ∈ S, p i) - q a * ∏ i ∈ S, q i =
      (p a-q a)*(∏ i ∈ S, p i) + q a * ((∏ i ∈ S, p i) - ∏ i ∈ S, q i) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (z a) y (norm_nonneg _) (by positivity))
      (mul_le_mul (g a) ih (norm_nonneg _) v)).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

#print axioms cap_unit
#print axioms cap_pair
#print axioms probe_cap_diff
#print axioms probe_cap
#print axioms probe_cap_move
#print axioms field_cap
#print axioms move_factors

end YMCS.Marked.XJ.Match.Compatible
