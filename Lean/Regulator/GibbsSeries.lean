import GibbsFour
import Mathlib.Analysis.Normed.Group.FunctionSeries
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

variable [Fintype I] [LinearOrder I]

def oneTerm (x : I → E) (a : α) := v a*V.term P x a

def actualLog (x : I → E) := (PatchLaw.exponent V P univ v x).re

variable {V P v}

omit [Fintype I] in
lemma Local.dominate (t : Local V P v A b) (a : α) (x : I → E) :
    ‖oneTerm V P v x a‖ ≤ P.t^V.p a*‖V.coeff a‖*(P.δ/P.t)^V.d a := by
  have k := P.tp
  have q := P.tp.trans_le P.td
  rw [oneTerm,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (t.unit a)).trans ?_
  rw [Input.term,norm_smul,norm_mul,Real.norm_of_nonneg
    (pow_nonneg P.tp.le _),mul_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.norm_prod_le _ _).trans ?_
  have y (j : Fin (V.d a)) : ‖V.coord a j (Input.clip P (x (V.loc a j)))‖ ≤ P.δ/P.t := by
    refine (V.unit a j _).trans ?_
    unfold Input.clip
    split
    · assumption
    rw [norm_zero]; positivity
  simpa only [prod_const,card_univ,Fintype.card_fin] using (prod_le_prod (s := univ)
    (fun j _ => norm_nonneg (V.coord a j (Input.clip P (x (V.loc a j)))))
    (fun j _ => y j))

lemma Local.terms (t : Local V P v A b) (x : I → E) :
    Summable (oneTerm V P v x) :=
  Summable.of_norm_bounded (CountableRows.fixed V P t.row) (fun a => t.dominate a x)

lemma Local.realSum (t : Local V P v A b) (x : I → E) :
    HasSum (fun a => Gibbs.atom V P v a x) (actualLog V P v x) := by
  have eq : PatchLaw.exponent V P univ v x = ∑' a, oneTerm V P v x a := by
    simp [PatchLaw.exponent,oneTerm]
  rw [actualLog,eq]
  exact Complex.hasSum_re (t.terms x).hasSum

variable [NormedSpace ℝ E]

def squash (R : ℝ) (x : E) := (R/max R ‖x‖) • x

omit [MeasurableSpace E] in
lemma squash_cont (r : 0 < R) : Continuous (squash (E := E) R) :=
  (continuous_const.div (continuous_const.max continuous_id.norm)
    (fun _ => (lt_max_of_lt_left r).ne')).smul continuous_id

omit [MeasurableSpace E] in
lemma squash_in (r : 0 < R) (x : E) : squash R x ∈ closedBall (0:E) R := by
  have p : 0 < max R ‖x‖ := lt_max_of_lt_left r
  rw [squash,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ p]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) r.le

omit [MeasurableSpace E] in
lemma squash_eq (r : 0 < R) {x : E} (hx : x ∈ closedBall (0:E) R) :
    squash R x = x := by
  rw [squash,max_eq_left (by simpa using hx : ‖x‖ ≤ R),div_self r.ne',one_smul]

omit [Fintype I] [LinearOrder I] in
lemma Coordinates.cont (c : Coordinates V) (a : α) (j) : Continuous (V.coord a j) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using c.lip a j x y

def exponent (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ) (x : I → E) :=
  actualLog V P v (fun i => squash (P.δ/P.t) (x i))

lemma physical {x : I → E} (h : x ∈ box I (P.δ/P.t)) :
    exponent V P v x = actualLog V P v x := by
  rw [exponent,show (fun i => squash (P.δ/P.t) (x i)) = x from
    funext fun i => squash_eq (zero_lt_one.trans_le (radius_one P)) (h i)]


lemma Local.continuous (t : Local V P v A b) (c : Coordinates V) :
    Continuous (exponent V P v) := by
  let W (x : I → E) (i : I) := squash (P.δ/P.t) (x i)
  have r := zero_lt_one.trans_le (radius_one P)
  have f (a : α) : Continuous (fun x => oneTerm V P v (W x) a) := by
    have z (x i) : Input.clip P (W x i) = W x i :=
      if_pos (by simpa using squash_in r (x i))
    simp only [oneTerm,Input.term,z]
    have e (j) : Continuous (fun x => V.coord a j (W x (V.loc a j))) :=
      (c.cont a j).comp ((squash_cont r).comp (continuous_apply _))
    fun_prop
  have u := continuous_tsum f (CountableRows.fixed V P t.row)
    (fun a x => t.dominate a (W x))
  have eq : exponent V P v = fun x => (∑' a, oneTerm V P v (W x) a).re := by
    funext x
    simp [exponent,actualLog,PatchLaw.exponent,oneTerm,W]
  rw [eq]
  exact Complex.continuous_re.comp u

lemma Local.hasSum (t : Local V P v A b) {x : I → E} (h : x ∈ box I (P.δ/P.t)) :
    HasSum (fun a => Gibbs.atom V P v a x) (exponent V P v x) := by
  rw [physical h]
  exact t.realSum x

end YMCS.Gibbs
end
