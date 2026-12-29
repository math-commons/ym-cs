import CrossTensor

/-!
# The two-copy test with no box means

Integrate the product of eight differences of bare clovers against
two copies of the complex density. Use a common second configuration
at all eight sites. The resulting numerator has exactly two factors
of the partition function.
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


variable {N : Shape} {β : ℝ} {k : ℤ} {δ ρ : ℝ} {ι : Type} [DecidableEq ι]

def piece (β : ℝ) (k : ℤ) (F : ι → Field N → ℂ) (S : Finset ι) :=
  expectation β k (fun U => ∏ i ∈ S, F i U)

lemma twin_inner (β : ℝ) (k : ℤ) {F : ι → Field N → ℂ}
    (h : ∀ i, Continuous (F i)) (T : Finset ι) (U : Field N) :
    expectation β k (fun V => ∏ i ∈ T, (F i U - F i V)) =
      ∑ S ∈ T.powerset, ((-1:ℂ)^S.card * piece β k F S) * ∏ i ∈ T \ S, F i U := by
  let H (S : Finset ι) (V : Field N) :=
    ((-1:ℂ)^S.card * ∏ i ∈ T \ S, F i U) * ∏ i ∈ S, F i V
  have c (S : Finset ι) : Continuous (H S) :=
    continuous_const.mul (continuous_finsetProd _ (fun i _ => h i))
  have g : (fun V => ∏ i ∈ T, (F i U - F i V)) = fun V => ∑ S ∈ T.powerset, H S V :=
    funext fun V => prod_sub (fun i => F i U) (fun i => F i V) T
  rw [g,← sum_mean_on β k _ H c]
  apply sum_congr rfl
  intro S _
  unfold H piece
  rw [expect_factor,mul_right_comm]

theorem twin_expand (β : ℝ) (k : ℤ) {F : ι → Field N → ℂ}
    (h : ∀ i, Continuous (F i)) {G : Field N → ℂ} (g : Continuous G) (T : Finset ι) :
    expectation β k (fun U => G U * expectation β k (fun V => ∏ i ∈ T, (F i U - F i V))) =
    ∑ S ∈ T.powerset, ((-1:ℂ)^S.card * piece β k F S) *
      expectation β k (fun U => G U * ∏ i ∈ T \ S, F i U) := by
  let H (S : Finset ι) (U : Field N) :=
    ((-1:ℂ)^S.card * piece β k F S) * (G U * ∏ i ∈ T \ S, F i U)
  have c (S : Finset ι) : Continuous (H S) :=
    continuous_const.mul (g.mul (continuous_finsetProd _ (fun i _ => h i)))
  have q (U : Field N) : G U * expectation β k (fun V => ∏ i ∈ T, (F i U - F i V)) =
      ∑ S ∈ T.powerset, H S U := by
    rw [twin_inner β k h,Finset.mul_sum]
    exact sum_congr rfl fun S _ => mul_left_comm _ _ _
  simp only [q,← sum_mean_on β k _ H c,H,expect_factor]

lemma twin_product (β : ℝ) (k : ℤ) {F : ι → Field N → ℂ}
    (h : ∀ i, Continuous (F i)) (T : Finset ι) :
    expectation β k (fun U => expectation β k (fun V => ∏ i ∈ T, (F i U - F i V))) =
    ∑ S ∈ T.powerset, (-1:ℂ)^S.card * (piece β k F S * piece β k F (T \ S)) := by
  simpa only [one_mul,mul_assoc,piece] using
    twin_expand β k h (continuous_const (y:=(1:ℂ))) T

def twinRead (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :=
  expectation (beta 1 o.a) k (fun U => expectation (beta 1 o.a) k (fun V =>
    ∏ v : Vertex, (baseY (site x v) p U - baseY (site x v) p V)))

lemma bare_sub (o : Mesh 1) (k : ℤ) (p : Label) (x : Site o.sides) (U V : Field o.sides) :
    baseY x p U - baseY x p V = ((o.a:ℂ)^4 / 4) *
      (localQ o.a (beta 1 o.a) k p x U - localQ o.a (beta 1 o.a) k p x V) := by
  rw [mul_sub,← bare_factor,← bare_factor]
  ring

theorem twin_eq (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :
    twinRead k p o x = ((o.a^32 / 4^8:ℝ):ℂ) * mixedRead k p o x univ := by
  let F := fun v => localQ o.a (beta 1 o.a) k p (site x v)
  have h (v) : Continuous (F v) := ((Y_continuous ..).sub continuous_const).div_const _
  have g : mixedRead k p o x univ =
      expectation (beta 1 o.a) k (fun U => expectation (beta 1 o.a) k (fun V =>
        ∏ v : Vertex, (F v U - F v V))) := (twin_product (beta 1 o.a) k h univ).symm
  rw [g]
  simp only [twinRead,bare_sub o k,prod_mul_distrib,prod_const,card_univ,vertex_count,
    div_pow,← pow_mul,expect_factor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rfl

theorem twin_positive (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x) :
    0 ≤ twinRead k p o x := by
  rw [twin_eq]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity,
    by rw [Complex.ofReal_im]⟩) (mixed_positive k p o x h)

theorem twin_comparison (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x) :
    o.a^32 / 4^8 * ‖read k p o x univ‖ ≤ (twinRead k p o x).re ∧
    (twinRead k p o x).re ≤ 256 * (o.a^32 / 4^8 * ‖read k p o x univ‖) := by
  obtain ⟨u,y⟩ := Complex.nonneg_iff.mp (mixed_positive k p o x h)
  have q : ‖mixedRead k p o x univ‖ = (mixedRead k p o x univ).re := by
    have z : mixedRead k p o x univ = ((mixedRead k p o x univ).re:ℂ) := Complex.ext rfl y.symm
    conv_lhs => rw [z,Complex.norm_real,Real.norm_of_nonneg u]
  rw [twin_eq,Complex.re_ofReal_mul,← q,mul_left_comm (256:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left (mixed_lower _ _ _ _ h) (by positivity),
    mul_le_mul_of_nonneg_left (mixed_upper _ _ _ _ h) (by positivity)⟩


def twinTotal (k : ℤ) (o : Mesh 1) :=
  (twinRead k (Cyclic.diag 0) o (pole o) + twinRead k mixed01 o (pole o)).re

def oppositeSum (k : ℤ) (o : Mesh 1) :=
  ‖opposite k (Cyclic.diag 0) o‖ + ‖opposite k mixed01 o‖

theorem twin_bounds (k : ℤ) (o : Mesh 1) (h : Interior (pole o)) :
    o.a^32 / 4^8 * oppositeSum k o ≤ twinTotal k o ∧
    twinTotal k o ≤ 256 * (o.a^32 / 4^8 * oppositeSum k o) := by
  have u := twin_comparison k (Cyclic.diag 0) o (pole o) h
  have v := twin_comparison k mixed01 o (pole o) h
  rw [twinTotal,Complex.add_re,oppositeSum,mul_add,mul_add (256:ℝ)]
  exact ⟨add_le_add u.1 v.1,add_le_add u.2 v.2⟩

/-- Use exactly two copies of the full density, with no mean and no
inverse of the partition function inside the integral. -/
def twinIntegral (k : ℤ) (p : Label) (o : Mesh 1) :=
  weighted (beta 1 o.a) k (fun U => weighted (beta 1 o.a) k (fun V =>
    ∏ v : Vertex, (baseY (site (pole o) v) p U - baseY (site (pole o) v) p V)))

def twinNumerator (k : ℤ) (o : Mesh 1) :=
  twinIntegral k (Cyclic.diag 0) o + twinIntegral k mixed01 o

theorem twin_normalize (k : ℤ) (p : Label) (o : Mesh 1) :
    twinIntegral k p o = Z o.sides (beta 1 o.a) k ^ 2 * twinRead k p o (pole o) := by
  simp only [twinIntegral,weighted_eq (beta_pos o).le,expect_factor,twinRead,sq,mul_assoc]

theorem twin_norm (k : ℤ) (o : Mesh 1) (h : Interior (pole o)) :
    ‖twinNumerator k o‖ = ‖Z o.sides (beta 1 o.a) k‖^2 * twinTotal k o := by
  have e := Complex.nonneg_iff.mp
    (add_nonneg (twin_positive k (Cyclic.diag 0) o _ h) (twin_positive k mixed01 o _ h))
  have u : twinRead k (Cyclic.diag 0) o (pole o) + twinRead k mixed01 o (pole o) =
      (twinTotal k o : ℂ) := Complex.ext rfl e.2.symm
  rw [twinNumerator,twin_normalize,twin_normalize,← mul_add,norm_mul,norm_pow,u,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ twinTotal k o from e.1)]

def TwinBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    let o := smallCube (1/(q:ℝ)) a
    ‖twinNumerator k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * (C * a^32)

lemma twin_le_iff (k : ℤ) (o : Mesh 1) (h : Interior (pole o)) (C : ℝ) :
    ‖twinNumerator k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * C ↔ twinTotal k o ≤ C := by
  rw [twin_norm k o h,mul_le_mul_iff_right₀
    (pow_pos (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)) 2)]


theorem twin_iff_opposite (k : ℤ) (δ : ℝ) : TwinBound k δ ↔ OppositeSchedule k δ := by
  have v : ∀ᶠ a in schedule δ, (meshFor a).a = a ∧ 0 < a :=
    (seed_spacing.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin)).filter_mono
      inf_le_left
  constructor
  · intro b
    refine b.mono fun q u => ?_
    obtain ⟨C,c⟩ := u
    let w := smallCube (1/(q:ℝ))
    have t : ∀ᶠ a in schedule δ, oppositeSum k (w a) ≤ C*4^8 := by
      filter_upwards [v,c] with a e y
      have h : Interior (pole (w a)) := pole_interior _ _
      have g := (twin_bounds k _ h).1.trans ((twin_le_iff k _ h (C*a^32)).mp y)
      have l : (w a).a = a := e.1
      rwa [l,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 4^8),
        mul_comm C (a^32),mul_assoc,mul_le_mul_iff_right₀ (pow_pos e.2 32)] at g
    exact ⟨⟨_,t.mono fun _ z => (le_add_of_nonneg_right (norm_nonneg _)).trans z⟩,
      ⟨_,t.mono fun _ z => (le_add_of_nonneg_left (norm_nonneg _)).trans z⟩⟩
  intro b
  refine b.mono fun q y => ?_
  obtain ⟨⟨C,c⟩,⟨D,d⟩⟩ := y
  refine ⟨256*((C+D)/4^8),?_⟩
  filter_upwards [v,c,d] with a e t s
  let o := smallCube (1/(q:ℝ)) a
  have h : Interior (pole o) := pole_interior _ _
  apply (twin_le_iff k o h _).mpr
  have l : o.a = a := e.1
  refine (twin_bounds k o h).2.trans ?_
  rw [l]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show oppositeSum k o ≤ C+D from add_le_add t s)
    (by positivity : (0:ℝ) ≤ a^32/4^8)) (by norm_num : (0:ℝ) ≤ 256)).trans_eq ?_
  ring

theorem twin_compactness (k : ℤ) (p : 0 < δ) :
    PhysicalCompact k ↔ TwinBound k.natAbs δ := by
  rw [opposite_compactness k p,twin_iff_opposite]

theorem twin_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ TwinBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [opposite_construction k u v b f p,twin_iff_opposite]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
