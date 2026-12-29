import NoiseMoment

/-!
# A coefficient bound on a fixed set of links

A monomial of degree d is charged its absolute coefficient times R^d.
No quotient by the relations of SU(2) is required.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}


inductive LinkPoly (T : Finset (Site M × Axis)) (R : ℝ) :
    ℝ → (Field M → ℂ) → Prop where
  | constant (z : ℂ) : LinkPoly T R ‖z‖ (fun _ => z)
  | add {a b : ℝ} {f g : Field M → ℂ}
      (u : LinkPoly T R a f) (v : LinkPoly T R b g) :
      LinkPoly T R (a+b) (fun W => f W + g W)
  | link {e : Site M × Axis} (t : e ∈ T) (i j : Color)
      {a : ℝ} {f : Field M → ℂ} (u : LinkPoly T R a f) :
      LinkPoly T R (R*a) (fun W => entryAt e i j W * f W)
  | lift {a b : ℝ} {f : Field M → ℂ}
      (u : LinkPoly T R a f) (v : a ≤ b) : LinkPoly T R b f

lemma LinkPoly.ct (p : LinkPoly T R b f) : Continuous f := by
  induction p with
  | constant => exact continuous_const
  | add _ _ x y => exact x.add y
  | link t i j _ x => exact (entry_ct _ i j).mul x
  | lift _ _ x => exact x

lemma LinkPoly.nonneg (p : LinkPoly T R b f) (r : 0 ≤ R) : 0 ≤ b := by
  induction p with
  | constant => exact norm_nonneg _
  | add _ _ x y => exact add_nonneg x y
  | link _ _ _ _ x => exact mul_nonneg r x
  | lift _ h x => exact x.trans h

lemma LinkPoly.scale (p : LinkPoly T R b f) (z : ℂ) :
    LinkPoly T R (‖z‖*b) (fun W => z*f W) := by
  induction p with
  | constant c => rw [← norm_mul]; exact LinkPoly.constant _
  | add _ _ x y =>
    simp only [mul_add]
    exact x.add y
  | link t i j _ x =>
    simp only [mul_left_comm z, mul_left_comm ‖z‖ R]
    exact LinkPoly.link t i j x
  | lift _ h x => exact x.lift (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma LinkPoly.mul (p : LinkPoly T R b f) (q : LinkPoly T R c g) (r : 0 ≤ R) :
    LinkPoly T R (b*c) (fun W => f W*g W) := by
  induction p with
  | constant z => exact q.scale z
  | add _ _ x y =>
    simp only [add_mul]
    exact x.add y
  | link t i j _ x =>
    simp only [mul_assoc]
    exact LinkPoly.link t i j x
  | lift _ h x => exact x.lift (mul_le_mul_of_nonneg_right h (q.nonneg r))

lemma LinkPoly.sub (p : LinkPoly T R b f) (q : LinkPoly T R c g) :
    LinkPoly T R (b+c) (fun W => f W-g W) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_mul,sub_eq_add_neg] using p.add (q.scale (-1))

lemma poly_entry {e : Site M × Axis} (t : e ∈ T) (i j : Color) (R : ℝ) :
    LinkPoly T R R (entryAt e i j) := by
  simpa only [norm_one,mul_one] using
    LinkPoly.link t i j (LinkPoly.constant (T:=T) (R:=R) 1)

lemma poly_sum {ι : Type} (S : Finset ι) {f : ι → Field M → ℂ}
    (q : ∀ i ∈ S, LinkPoly T R b (f i)) :
    LinkPoly T R (S.card*b) (fun W => ∑ i ∈ S, f i W) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [norm_zero,card_empty,Nat.cast_zero,zero_mul,sum_empty] using
      (LinkPoly.constant (T:=T) (R:=R) 0)
  | @insert i S h ih =>
    simp only [sum_insert h,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm (_*b)]
    exact (q _ (mem_insert_self ..)).add (ih fun j u => q _ (mem_insert_of_mem u))

#print axioms LinkPoly.ct
#print axioms LinkPoly.nonneg
#print axioms LinkPoly.scale
#print axioms LinkPoly.mul
#print axioms LinkPoly.sub
#print axioms poly_entry
#print axioms poly_sum

end YMCS.Marked.XJ.Match.Compatible
