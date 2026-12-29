import StepTransfer

/-!
# Parent sites on successive subdivisions are nonexpanding
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}


def priorSite (l : ℕ+) (N : Shape) (i : ℕ) (x : Site (subGrid l N (i+1))) :
    Site (subGrid l N i) := fun a => ↑((x a).val / l.val)

lemma lattice_step (l : ℕ+) (N : Shape) (i : ℕ) (a : Axis) :
    (subGrid l N (i+1) a).val = l.val * (subGrid l N i a).val := by
  change l.val^(i+1)*(N a).val = l.val * (l.val^i*(N a).val)
  rw [pow_succ',mul_assoc]

lemma prior_val (x : Site (subGrid l N (i+1))) (a : Axis) :
    (priorSite l N i x a).val = (x a).val / l.val :=
  ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul l.pos).mpr
    (by rw [mul_comm,← lattice_step];exact ZMod.val_lt _))

lemma prior_parent (x : Site (subGrid l N (i+1))) :
    parent (dilation l i) N (priorSite l N i x) = parent (dilation l (i+1)) N x := by
  funext a
  change (((priorSite l N i x a).val / l.val^i : ℕ) : ZMod (N a).val) = ↑((x a).val / l.val^(i+1))
  rw [prior_val,Nat.div_div_eq_div_mul,pow_succ']

lemma quotient_length {m a b c : ℕ} (s : 0 < m) (h : b ≤ a) :
    min (a/m-b/m) (c-(a/m-b/m)) ≤ min (a-b) (m*c-(a-b)) := by
  have u := Nat.div_le_div_right (c:=m) h
  have x := Nat.mod_add_div a m
  have y := Nat.mod_add_div b m
  have z := Nat.mod_lt b s
  have t := Nat.mod_lt a s
  have q : a/m-b/m ≤ a-b := by
    by_cases e : a/m = b/m
    · omega
    have p := Nat.mul_le_mul_left (a/m-b/m-1) (show 1 ≤ m from s)
    have v : m*(a/m) = m*(b/m) + m + m*(a/m-b/m-1) := by
      rw [← mul_add_one (a:=m) (b:=b/m),← mul_add]
      congr 1
      omega
    rw [mul_comm _ m,mul_one] at p
    omega
  have w : c-(a/m-b/m) ≤ m*c-(a-b) := by
    by_cases e : c ≤ a/m-b/m
    · omega
    have p := Nat.mul_le_mul_left (c-(a/m-b/m)-1) (show 1 ≤ m from s)
    have v : m*c + m*(b/m) = m*(a/m) + m + m*(c-(a/m-b/m)-1) := by
      rw [← mul_add_one (a:=m) (b:=a/m),← mul_add,← mul_add]
      congr 1
      omega
    rw [mul_comm _ m,mul_one] at p
    omega
  exact min_le_min q w


open YMCS.Torus.Prediction

lemma step_order (x y : Site (subGrid l N (i+1))) (a : Axis)
    (h : (y a).val ≤ (x a).val) :
    (offset (priorSite l N i y) (priorSite l N i x) a).natAbs ≤ (offset y x a).natAbs := by
  have r : (priorSite l N i y a).val ≤ (priorSite l N i x a).val := by
    rw [prior_val,prior_val]
    exact Nat.div_le_div_right h
  rw [Ward.Path.offset,Ward.Path.offset,ZMod.valMinAbs_natAbs_eq_min,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_sub r,ZMod.val_sub h,prior_val,prior_val]
  have t := quotient_length (c:=(subGrid l N i a).val) l.pos h
  rw [← lattice_step] at t
  exact t

lemma prior_distance (x y : Site (subGrid l N (i+1))) :
    dist (locate (priorSite l N i x)) (locate (priorSite l N i y)) ≤
      dist (locate x) (locate y) := by
  change |(1:ℝ)| * length _ _ ≤ |(1:ℝ)| * length x y
  rw [abs_one,one_mul,one_mul,length,length]
  apply sum_le_sum
  intro a _
  apply Nat.cast_le.mpr
  rcases le_total (y a).val (x a).val with h|h
  · exact step_order x y a h
  have same (M : Shape) (v w : Site M) :
      (offset v w a).natAbs = (offset w v a).natAbs := by
    rw [Ward.Path.offset,Ward.Path.offset,← neg_sub (v a) (w a),ZMod.natAbs_valMinAbs_neg]
  rw [same,same (subGrid l N (i+1)) y x]
  exact step_order y x a h

#print axioms lattice_step
#print axioms prior_val
#print axioms prior_parent
#print axioms quotient_length
#print axioms step_order
#print axioms prior_distance

end YMCS.Marked.XJ.Match.Compatible.LocalLift
