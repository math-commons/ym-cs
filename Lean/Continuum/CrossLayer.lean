import CrossCylinder

/-!
# Jensen on one layer

Use the positive marginal for the tangent to the exponential. The
linear identities for the real part apply even off the layer.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist
variable {N : Shape} {β : ℝ} {k : ℤ} {d : ℕ}
variable {e : (N 2).val = d+1} {F G : Field N → ℝ}

lemma real_sub (β : ℝ) (k : ℤ) (a : Continuous F) (b : Continuous G) :
    readReal β k (fun U => F U - G U) = readReal β k F - readReal β k G := by
  rw [read_real_eq (F:=fun U => F U - G U) _ _ (a.sub b),
    read_real_eq _ _ a,read_real_eq _ _ b]
  simp only [sub_mul]
  apply integral_sub
  · exact (a.mul (Block.rho_cont _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (b.mul (Block.rho_cont _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma real_mul (β : ℝ) (k : ℤ) (r : ℝ) (F : Field N → ℝ) :
    readReal β k (fun U => r * F U) = r * readReal β k F := by
  simp only [readReal,Complex.ofReal_mul,expect_factor,Complex.re_ofReal_mul]

lemma real_sum (β : ℝ) (k : ℤ) {J : Type} [Fintype J] {A : J → Field N → ℝ}
    (a : ∀ i, Continuous (A i)) :
    readReal β k (fun U => ∑ i, A i U) = ∑ i, readReal β k (A i) := by
  rw [read_real_eq _ _ (continuous_finsetSum _ fun i _ => a i)]
  simp only [sum_mul]
  refine (integral_finsetSum _ ?_).trans (sum_congr rfl fun i _ => (read_real_eq _ _ (a i)).symm)
  exact fun i _ => ((a i).mul (Block.rho_cont _ _ _)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma real_const (p : 0 ≤ β) (k : ℤ) (N : Shape) (c : ℝ) :
    readReal β k (fun _ : Field N => c) = c := by
  rw [readReal,expectation,integral_mul_const,mul_comm,mul_div_assoc]
  change ((c:ℂ) * (Torus.Z N β k / Torus.Z N β k)).re = _
  rw [div_self (partition_ne p k N),mul_one,Complex.ofReal_re]

lemma real_slide (β : ℝ) (k : ℤ) (a : Continuous F) (v : Site N) :
    readReal β k (fun U => F (slide v U)) = readReal β k F :=
  (congrArg Complex.re (same_expectation (slide_law v) (fun U => density_slide v U β k) _
      (Complex.continuous_ofReal.comp a))).symm

lemma plane_mono (p : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val)
    (c : Continuous F) (f : PlaneRead F) (a : Continuous G) (g : PlaneRead G)
    (b : ∀ U, F U ≤ G U) : readReal β k F ≤ readReal β k G := by
  rw [← sub_nonneg,← real_sub _ _ a c]
  refine plane_positive p k h (a.sub c) ?_ (fun U => sub_nonneg.mpr (b U))
  intro U V w
  exact congrArg₂ (· - ·) (g _ _ w) (f _ _ w)

lemma plane_exp (p : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val) (c : Continuous F)
    (s : PlaneRead F) :
    1 ≤ readReal β k (fun U => Real.exp (F U - readReal β k F)) := by
  let b := readReal β k F - 1
  have g : Continuous (fun U => F U - b) := c.sub continuous_const
  have a : Continuous (fun U => Real.exp (F U - readReal β k F)) :=
    (c.sub continuous_const).rexp
  have u : PlaneRead (fun U => F U - b) := fun U V h => by simp only [s U V h]
  have v : PlaneRead (fun U => Real.exp (F U - readReal β k F)) :=
    fun U V h => by simp only [s U V h]
  have w := plane_mono p k h g u a v (fun U => by
    unfold b
    linarith [Real.add_one_le_exp (F U - readReal β k F)])
  rw [real_sub _ _ c continuous_const,real_const p] at w
  unfold b at w
  linarith

lemma slice_zero (e : (N 2).val = d+1) : Plane.clock e 0 = (0 : ZMod (N 2).val) := by
  exact ZMod.val_injective _ ((Plane.clock_val e 0).trans ZMod.val_zero.symm)

lemma links_read (e : (N 2).val = d+1) (f : Links N → ℝ) :
    PlaneRead (fun U => f (Plane.links e U 0)) := by
  intro U V h
  apply congrArg f
  funext a
  apply h
  · exact slice_zero e
  · exact Fin.castSucc_ne_last _

theorem layer_repeat (p : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val) (e : (N 2).val = d+1)
    {f : Links N → ℝ} (c : Continuous f) :
    Real.exp (((d:ℝ)+1) * readReal β k (fun U => f (Plane.links e U 0))) ≤
      readReal β k (fun U => Real.exp (∑ i, f (Plane.links e U i))) := by
  let L := fun U => f (Plane.links e U 0)
  let m := readReal β k L
  obtain ⟨C,b⟩ := (isCompact_univ.image c).bddAbove
  let A : Mask (Links N) := ⟨fun x => Real.exp (f x - C),
    (c.sub continuous_const).rexp.measurable,fun _ => (Real.exp_pos _).le,
    fun x => Real.exp_le_one_iff.mpr (sub_nonpos.mpr (b (Set.mem_image_of_mem _ (Set.mem_univ x))))⟩
  let u := Real.exp (C-m)
  have v : Continuous L := c.comp (slice_map_cont e 0)
  have q : 1 ≤ u * readReal β k (fun U => A.f (Plane.links e U 0)) := by
    rw [← real_mul]
    refine (plane_exp p k h v (links_read e f)).trans_eq ?_
    apply congrArg (readReal β k)
    funext U
    change Real.exp (L U - m) = Real.exp (C-m) * Real.exp (L U - C)
    rw [← Real.exp_add]
    congr 1
    ring
  have r := mask_repeat p k e A (show 0 ≤ u from (Real.exp_pos _).le)
  have z : 1 ≤ u^(d+1) * readReal β k (fun U => ∏ i, A.f (Plane.links e U i)) := by
    linarith only [r,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (d:ℝ)+1)]
  let y := Real.exp (((d:ℝ)+1)*m)
  refine (le_mul_of_one_le_right (show 0 ≤ y from (Real.exp_pos _).le) z).trans_eq ?_
  rw [← mul_assoc,← real_mul]
  apply congrArg (readReal β k)
  funext U
  change Real.exp (((d:ℝ)+1)*m) * Real.exp (C-m)^(d+1) *
    (∏ i, Real.exp (f (Plane.links e U i) - C)) = _
  rw [← Real.exp_nat_mul,← Real.exp_sum,← Real.exp_add,← Real.exp_add,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  congr 1
  ring

end YMCS.Marked.XJ.Match.Cross.Gram.Board
