import CrossDirection

/-!
# One complex clover in the two-copy rectangle test

The two real entries 00 and 01 are even for reflection in time. At half
a period a common translation exchanges the endpoints. The two cross
terms therefore cancel. Use opposite signs of i in the insertions and
the same complex density in both copies.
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


variable {o : Mesh 1} {q : ℕ} {k : ℤ} {N : Shape} {β : ℝ} {F G : Field N → ℂ}

lemma pole_swap (b : PairBox q o) :
    ∃ y : Site o.sides, pole o + y = reflectSite (pole o) ∧ reflectSite (pole o) + y = pole o := by
  let n := (o.sides 2).val
  have h : n = 4*⌊(1/(q:ℝ))/o.a⌋₊+22 := b.2
  have a : (↑(n/4):ZMod n) + ↑(n/4) + 1 = ↑(n/2) := by
    rw [← Nat.cast_add,← Nat.cast_add_one]
    exact congrArg _ (by omega : n/4+n/4+1=n/2)
  have g : (↑(n/2):ZMod n) + ↑(n/2) = 0 := by
    rw [← Nat.cast_add,show n/2+n/2=n by omega,ZMod.natCast_self]
  refine ⟨reflectSite (pole o) - pole o,add_sub_cancel ..,?_⟩
  funext j
  simp only [Pi.add_apply,Pi.sub_apply]
  by_cases e : j = 2
  · subst j
    rw [time_read]
    change -(↑(n/4):ZMod n)-1+(-(↑(n/4):ZMod n)-1-↑(n/4)) = ↑(n/4)
    linear_combination -2*a - g
  rw [reflected_space _ e,sub_self,add_zero]

def atPole (k : ℤ) (o : Mesh 1) (p : Label) (i : Fin 2) : Field o.sides → ℂ :=
  signal k (fun _ => p) (pairAtPole o) i

lemma atPole_cont (k : ℤ) (o : Mesh 1) (p : Label) (i : Fin 2) :
    Continuous (atPole k o p i) := signal_cont k (fun _ => p) (pairAtPole o) i

lemma atPole_null (k : ℤ) (o : Mesh 1) (p : Label) (i : Fin 2) :
    expectation (beta 1 o.a) k (atPole k o p i) = 0 :=
  signal_null k (fun _ => p) (pairAtPole o) i

lemma pole_symmetry (k : ℤ) (p l : Label) (b : PairBox q o) :
    expectation (beta 1 o.a) k (fun U => atPole k o p 0 U * atPole k o l 1 U) =
    expectation (beta 1 o.a) k (fun U => atPole k o l 0 U * atPole k o p 1 U) := by
  obtain ⟨v,a,c⟩ := pole_swap b
  have f : Continuous (fun U => atPole k o p 0 U * atPole k o l 1 U) :=
    (atPole_cont k o p 0).mul (atPole_cont k o l 1)
  rw [same_expectation (slide_law v) (fun U => density_slide _ U (beta 1 o.a) k) _ f]
  apply congrArg (expectation _ _)
  funext U
  change localQ o.a (beta 1 o.a) k p (pole o) (slide v U) * localQ o.a (beta 1 o.a) k l (reflectSite (pole o)) (slide v U) = _
  rw [← q_move,← q_move,a,c,mul_comm]
  rfl

lemma pole_value (k : ℤ) (o : Mesh 1) (p : Label) :
    expectation (beta 1 o.a) k (fun U => atPole k o p 0 U * atPole k o p 1 U) =
    pairValue k p o := by
  simp only [pairValue,localRead,prodMean,Fin.prod_univ_two,atPole,signal]
  rfl

lemma add_expectation (β : ℝ) (k : ℤ) (f : Continuous F) (g : Continuous G) :
    expectation β k (fun U => F U + G U) = expectation β k F + expectation β k G := by
  have c : Continuous (fun U => F U + G U) := f.add g
  have d := lin_sub β k c g
  simp only [add_sub_cancel_right] at d
  exact sub_eq_iff_eq_add.mp d

def polarQ (k : ℤ) (o : Mesh 1) (t : ℂ) (i : Fin 2) (U : Field o.sides) :=
  atPole k o (Cyclic.diag 0) i U + t * atPole k o mixed01 i U

lemma polar_cont (k : ℤ) (o : Mesh 1) (t : ℂ) (i : Fin 2) :
    Continuous (polarQ k o t i) :=
  (atPole_cont ..).add (continuous_const.mul (atPole_cont ..))

lemma polar_null (k : ℤ) (o : Mesh 1) (t : ℂ) (i : Fin 2) :
    expectation (beta 1 o.a) k (polarQ k o t i) = 0 := by
  have f : Continuous (fun U => t * atPole k o mixed01 i U) :=
    continuous_const.mul (atPole_cont ..)
  unfold polarQ
  rw [add_expectation _ _ (atPole_cont ..) f,
    expect_factor,atPole_null,atPole_null,mul_zero,add_zero]

def polarSize (k : ℤ) (o : Mesh 1) :=
  ‖pairValue k (Cyclic.diag 0) o‖ + ‖pairValue k mixed01 o‖

theorem polar_identity (k : ℤ) (b : PairBox q o) :
    expectation (beta 1 o.a) k (fun U => polarQ k o Complex.I 0 U * polarQ k o (-Complex.I) 1 U) =
    (polarSize k o : ℂ) := by
  let W := fun p l U => atPole k o p 0 U * atPole k o l 1 U
  have c (p l) : Continuous (W p l) :=
    (atPole_cont k o p 0).mul (atPole_cont k o l 1)
  let d := Cyclic.diag 0
  let m := mixed01
  have a : (fun U => polarQ k o Complex.I 0 U * polarQ k o (-Complex.I) 1 U) =
      fun U => (W d d U + W m m U) + Complex.I * (W m d U - W d m U) := by
    funext U
    unfold polarQ W d m
    ring_nf
    rw [Complex.I_sq]
    ring
  have l : Continuous (fun U => W d d U + W m m U) := (c ..).add (c ..)
  have r : Continuous (fun U => Complex.I * (W m d U - W d m U)) :=
    continuous_const.mul ((c ..).sub (c ..))
  rw [a,add_expectation _ _ l r,add_expectation _ _ (c ..) (c ..),expect_factor,
    ← lin_sub _ _ (c ..) (c ..)]
  unfold W
  rw [pole_symmetry k m d b,sub_self,mul_zero,add_zero,pole_value,pole_value,
    polarSize,Complex.ofReal_add,← signed_pair k _ b,← signed_pair k _ b,
    show parity 2 (Cyclic.diag 0) = 1 by simp [parity,Cyclic.diag],
    show parity 2 mixed01 = 1 by simp [parity,mixed01],one_mul,one_mul]

def polarW (o : Mesh 1) (t : ℂ) (x : Site o.sides) (U : Field o.sides) :=
  baseY x (Cyclic.diag 0) U + t * baseY x mixed01 U

def polarIntegral (k : ℤ) (o : Mesh 1) :=
  weighted (beta 1 o.a) k (fun U => weighted (beta 1 o.a) k (fun V =>
    (polarW o Complex.I (pole o) U - polarW o Complex.I (pole o) V) *
    (polarW o (-Complex.I) (reflectSite (pole o)) U -
      polarW o (-Complex.I) (reflectSite (pole o)) V)))

lemma polar_difference (k : ℤ) (o : Mesh 1) (t : ℂ) (i : Fin 2) (U V : Field o.sides) :
    polarW o t ((pairAtPole o).node i) U - polarW o t ((pairAtPole o).node i) V =
      ((o.a:ℂ)^4/4) * (polarQ k o t i U - polarQ k o t i V) := by
  let z : Site o.sides := (pairAtPole o).node i
  have u := bare_sub o k (Cyclic.diag 0) z U V
  have v := bare_sub o k mixed01 z U V
  change (baseY z (Cyclic.diag 0) U + t * baseY z mixed01 U) -
    (baseY z (Cyclic.diag 0) V + t * baseY z mixed01 V) = _
  rw [add_sub_add_comm,← mul_sub,u,v]
  unfold polarQ atPole signal
  simp only [pairAtPole] at *
  unfold z at *
  simp only [pairAtPole] at *
  ring

theorem polar_integral_eq (k : ℤ) (b : PairBox q o) :
    polarIntegral k o =
      Z o.sides (beta 1 o.a) k ^ 2 * ((o.a:ℂ)^8 / 8) * (polarSize k o:ℂ) := by
  have d := centered_double (beta_pos o).le k (polar_cont k o Complex.I 0)
    (polar_cont k o (-Complex.I) 1) (polar_null ..) (polar_null ..)
  have a := polar_difference k o Complex.I 0
  have e := polar_difference k o (-Complex.I) 1
  simp only [pairAtPole,Matrix.cons_val_zero,Matrix.cons_val_one] at a e
  simp only [polarIntegral,weighted_eq (beta_pos o).le,a,e,
    mul_mul_mul_comm ((o.a:ℂ)^4/4) _ ((o.a:ℂ)^4/4),expect_factor]
  rw [d,polar_identity k b]
  ring

lemma polar_nonneg (k : ℤ) (o : Mesh 1) : 0 ≤ polarSize k o := add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma polar_le_total (k : ℤ) (o : Mesh 1) : polarSize k o ≤ pairTotal k o := by
  have e : Cyclic.diag 0 ≠ mixed01 := by decide
  have t := sum_le_sum_of_subset_of_nonneg (subset_univ ({Cyclic.diag 0,mixed01} : Finset Label))
    (f:=fun p => ‖pairValue k p o‖) (fun _ _ _ => norm_nonneg _)
  rwa [sum_pair e] at t

lemma polar_le (k : ℤ) (b : PairBox q o) (C : ℝ) :
    ‖polarIntegral k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * (C * o.a^8) ↔
      polarSize k o ≤ 8*C := by
  rw [polar_integral_eq k b,norm_mul,norm_mul,norm_pow,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg o.pos.le,Complex.norm_real,Real.norm_of_nonneg (polar_nonneg ..)]
  norm_num
  rw [mul_assoc,mul_le_mul_iff_right₀
    (pow_pos (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)) 2),
    div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
  rw [show C * o.a^8 * 8 = o.a^8 * (8*C) by ring,mul_le_mul_iff_right₀ (pow_pos o.pos 8)]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
