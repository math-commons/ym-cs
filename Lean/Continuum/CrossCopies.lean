import CrossSchedule

/-!
# A five-copy criterion without box means

Use one common field U and an independent copy for each of the four
reflected pairs. The two differences in a pair use the same copy. The
sixteen terms after expansion are nonnegative by reflection positivity.
The sharp chessboard bound controls each by the original eight-point
reading, so no constants depending on the lattice enter the comparison.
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

variable {N : Shape} {β δ : ℝ} {k : ℤ} {o : Mesh 1} {p : Label}
variable {F G : Field N → ℂ} {S : Finset Vertex} {x : Site o.sides}

/-- A separate inner integration for each v. Both members of a pair
are compared to the same field V at their respective sites. -/
def differencePair (k : ℤ) (p : Label) (o : Mesh 1) (v : Vertex) (U : Field o.sides) :=
  let z := site (endpoint o) v
  let w := site (endpoint o) (flip 2 v)
  expectation (beta 1 o.a) k (fun V =>
    (baseY z p U - baseY z p V) * (baseY w p U - baseY w p V))

def copies (k : ℤ) (p : Label) (o : Mesh 1) :=
  expectation (beta 1 o.a) k (fun U => ∏ v ∈ face, differencePair k p o v U)

lemma mean_product (b : 0 ≤ β) (k : ℤ) (f : Continuous F) (g : Continuous G)
    (a : expectation β k F = 0) (d : expectation β k G = 0) (x y : ℂ) :
    expectation β k (fun V => (x - F V) * (y - G V)) =
      x * y + expectation β k (fun V => F V * G V) := by
  have h (V) : (x - F V) * (y - G V) = (x*y - x * G V) - (y * F V - F V * G V) := by ring
  simp only [h]
  have sub (P Q : Field N → ℂ) (a : Continuous P) (b : Continuous Q) :
      expectation β k (fun V => P V - Q V) = expectation β k P - expectation β k Q :=
    (lin_sub β k a b).symm
  rw [sub (fun V => x*y - x * G V) (fun V => y * F V - F V * G V)
    (continuous_const.sub (continuous_const.mul g)) ((continuous_const.mul f).sub (f.mul g)),
    sub (fun _ => x*y) (fun V => x * G V) continuous_const (continuous_const.mul g),
    sub (fun V => y * F V) (fun V => F V * G V) (continuous_const.mul f) (f.mul g),
    normalized b,expect_factor,expect_factor,a,d]
  ring

def leg (k : ℤ) (p : Label) (o : Mesh 1) (v : Vertex) :=
  localQ o.a (beta 1 o.a) k p (site (endpoint o) v)

lemma leg_properties (k : ℤ) (p : Label) (o : Mesh 1) (v : Vertex) :
    Continuous (leg k p o v) ∧ expectation (beta 1 o.a) k (leg k p o v) = 0 := by
  rw [leg,← LeafTest.curvature_eq]
  exact ⟨LeafTest.center_cont ..,mean_zero (beta_pos o).le k ((LeafTest.curvature ..).cont _)⟩

def plane (k : ℤ) (p : Label) (o : Mesh 1) (S : Finset Vertex) :=
  read k p o (endpoint o) (join S S)

def grain (k : ℤ) (p : Label) (o : Mesh 1) (v : Vertex) (U : Field o.sides) :=
  leg k p o v U * leg k p o (flip 2 v) U

lemma grain_product (k : ℤ) (p : Label) (o : Mesh 1) (u : Front S) (U : Field o.sides) :
    ∏ v ∈ S, grain k p o v U = insertions k p o (endpoint o) (join S S) U := by
  simp only [grain,leg,insertions,join,prod_union (disjoint u u),
    prod_image (flip_inj 2).injOn,prod_mul_distrib]

lemma pair_value (k : ℤ) (p : Label) (o : Mesh 1) (v : Vertex) (u : v ∈ face) (U : Field o.sides) :
    differencePair k p o v U =
      ((o.a:ℂ)^4/4)^2 * (grain k p o v U + plane k p o {v}) := by
  have m (v : Vertex) (V : Field o.sides) :
      baseY (site (endpoint o) v) p U - baseY (site (endpoint o) v) p V =
        ((o.a:ℂ)^4/4) * (leg k p o v U - leg k p o v V) := by
    rw [mul_sub,leg,← bare_factor,← bare_factor]
    ring
  have d : Front {v} := by simpa [Front] using face_front v u
  have h : plane k p o {v} = expectation (beta 1 o.a) k (grain k p o v) := by
    apply congrArg (expectation (beta 1 o.a) k)
    funext V
    rw [← grain_product k p o d,prod_singleton]
  obtain ⟨f,a⟩ := leg_properties k p o v
  obtain ⟨g,b⟩ := leg_properties k p o (flip 2 v)
  simp only [differencePair,m,mul_mul_mul_comm ((o.a:ℂ)^4/4) _ ((o.a:ℂ)^4/4),← sq,expect_factor]
  rw [mean_product (beta_pos o).le k f g a b,h]
  rfl

lemma sub_front (s : S ⊆ face) : Front S :=
  fun v h => face_front v (s h)

def term (k : ℤ) (p : Label) (o : Mesh 1) (S : Finset Vertex) :=
  (∏ v ∈ face \ S, plane k p o {v}) * plane k p o S

theorem copies_eq (k : ℤ) (p : Label) (o : Mesh 1) :
    copies k p o = ((o.a^32/4^8 : ℝ):ℂ) * ∑ S ∈ face.powerset, term k p o S := by
  let c := ((o.a:ℂ)^4/4)^2
  let A := fun S => ∏ v ∈ face \ S, plane k p o {v}
  let G := fun S U => A S * insertions k p o (endpoint o) (join S S) U
  have h (U : Field o.sides) : ∏ v ∈ face, differencePair k p o v U =
      ((o.a^32/4^8 : ℝ):ℂ) * ∑ S ∈ face.powerset, G S U := by
    have eq : c^face.card = ((o.a^32/4^8 : ℝ):ℂ) := by
      unfold c
      rw [face_count,← pow_mul,div_pow,← pow_mul,Complex.ofReal_div,
        Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_ofNat]
    rw [prod_congr (s₂:=face) rfl (fun v hv => pair_value k p o v hv U),
      prod_mul_distrib,prod_const,← eq,prod_add]
    refine congrArg (c^face.card * ·) (sum_congr rfl fun S u => ?_)
    rw [grain_product k p o (sub_front (mem_powerset.mp u)),mul_comm]
  have z (S : Finset Vertex) : Continuous (G S) := continuous_const.mul (cont_insert ..)
  simp only [copies,h,expect_factor,← sum_mean_on (beta 1 o.a) k _ G z]
  simp only [G,expect_factor,A,term,plane,read]

lemma plane_signed (k : ℤ) (p : Label) (o : Mesh 1)
    (h : Interior (endpoint o)) (s : S ⊆ face) :
    0 ≤ (∏ _v ∈ S, parity 2 p) * plane k p o S := by
  obtain ⟨r,e,b⟩ := h 2
  have d := sub_front s
  have z := (front_early (o:=o) (x:=endpoint o) k p (r:=r) e b d).pos (beta_pos o).le k
  rw [pair_read_eq k p o _ d d] at z
  exact z

lemma term_nonneg (k : ℤ) (p : Label) (o : Mesh 1)
    (h : Interior (endpoint o)) (s : S ⊆ face) : 0 ≤ term k p o S := by
  have t (v : Vertex) (u : v ∈ face \ S) : 0 ≤ parity 2 p * plane k p o {v} := by
    simpa only [prod_singleton] using
      plane_signed k p o h (singleton_subset_iff.mpr (mem_sdiff.mp u).1)
  have a := mul_nonneg (prod_nonneg t) (plane_signed k p o h s)
  have z : parity 2 p ^ 4 = 1 := by unfold parity; split <;> norm_num
  rw [prod_mul_distrib,mul_mul_mul_comm,prod_sdiff s,prod_const,face_count,z,one_mul] at a
  exact a

lemma plane_power (k : ℤ) (p : Label) (o : Mesh 1) (h : Interior (endpoint o)) (s : S ⊆ face) :
    ‖plane k p o S‖^8 ≤ ‖test k p o‖^(S.card + S.card) := by
  have y := chessboard_pow k p o (endpoint o) h (join S S)
  have z := sub_front s
  rwa [join,card_union_of_disjoint (disjoint z z),card_image_of_injective _ (flip_inj 2)] at y

lemma term_norm (k : ℤ) (p : Label) (o : Mesh 1) (h : Interior (endpoint o)) (s : S ⊆ face) :
    ‖term k p o S‖ ≤ ‖test k p o‖ := by
  let B := ‖test k p o‖
  have b : 0 ≤ B := norm_nonneg _
  have g (v : Vertex) (u : v ∈ face \ S) : ‖plane k p o {v}‖^8 ≤ B^2 := by
    simpa only [card_singleton] using plane_power k p o h (singleton_subset_iff.mpr (mem_sdiff.mp u).1)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) b (by decide : 8 ≠ 0)).mp
  rw [term,norm_mul,mul_pow,norm_prod,← prod_pow]
  refine (mul_le_mul (prod_le_prod (fun _ _ => by positivity) g) (plane_power k p o h s)
    (by positivity) (by positivity)).trans_eq ?_
  have e : S.card ≤ 4 := face_count ▸ card_le_card s
  rw [prod_const,card_sdiff_of_subset s,face_count,← pow_mul,← pow_add,
    show 2 * (4 - S.card) + (S.card + S.card) = 8 by omega]

theorem sum_bound (k : ℤ) (p : Label) (o : Mesh 1) (h : Interior (endpoint o)) :
    (test k p o).re ≤ (∑ S ∈ face.powerset, term k p o S).re ∧
    (∑ S ∈ face.powerset, term k p o S).re ≤ 16 * ‖test k p o‖ := by
  have d : term k p o face = test k p o := by simp [term,plane,face_join,test]
  rw [Complex.re_sum]
  constructor
  · rw [← d]
    exact single_le_sum (fun S u => (Complex.nonneg_iff.mp
      (term_nonneg k p o h (mem_powerset.mp u))).1) (mem_powerset.mpr (Subset.refl _))
  refine (sum_le_sum (fun S u => (Complex.re_le_norm _).trans
    (term_norm k p o h (mem_powerset.mp u)))).trans_eq ?_
  rw [sum_const,card_powerset,face_count,nsmul_eq_mul]
  norm_num

/-- Each of the sixteen terms is real and nonnegative, including for
a label odd under the chosen time reflection. -/
theorem copies_nonneg (k : ℤ) (p : Label) (o : Mesh 1) (h : Interior (endpoint o)) :
    0 ≤ copies k p o := by
  rw [copies_eq]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩)
    (sum_nonneg (fun S u => term_nonneg k p o h (mem_powerset.mp u)))

theorem copies_comparison (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    (bare k p (resized o d)).re ≤ (copies k p (resized o d)).re ∧
      (copies k p (resized o d)).re ≤ 16 * (bare k p (resized o d)).re := by
  have h := sum_bound k p _ (endpoint_interior o d)
  have z : 0 ≤ (resized o d).a^32 / 4^8 := by positivity
  rw [bare_eq,copies_eq,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  refine ⟨mul_le_mul_of_nonneg_left h.1 z,?_⟩
  refine (mul_le_mul_of_nonneg_left h.2 z).trans_eq ?_
  conv_rhs => rw [test_real,Complex.ofReal_re]
  ring

def five (k : ℤ) (o : Mesh 1) :=
  (copies k (Cyclic.diag 0) o + copies k mixed01 o).re

theorem five_comparison (k : ℤ) (ρ a : ℝ) :
    total k (smallCube ρ a) ≤ five k (smallCube ρ a) ∧
    five k (smallCube ρ a) ≤ 16 * total k (smallCube ρ a) := by
  have u := copies_comparison k (Cyclic.diag 0) (meshFor a) (⌊ρ/a⌋₊+1)
  have v := copies_comparison k mixed01 (meshFor a) (⌊ρ/a⌋₊+1)
  rw [total,five,Complex.add_re,Complex.add_re,mul_add]
  exact ⟨add_le_add u.1 v.1,add_le_add u.2 v.2⟩

def FiveBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    five k (smallCube (1/(q:ℝ)) a) ≤ C * a^32

theorem five_iff_clover (k : ℤ) (δ : ℝ) : FiveBound k δ ↔ CloverBound k δ := by
  constructor
  · intro b
    refine b.mono fun q h => ?_
    obtain ⟨C,c⟩ := h
    exact ⟨C,c.mono fun a z => (five_comparison _ _ _).1.trans z⟩
  intro b
  refine b.mono fun q h => ?_
  obtain ⟨C,c⟩ := h
  refine ⟨16*C,?_⟩
  filter_upwards [c] with a y
  rw [mul_assoc]
  exact (five_comparison _ _ _).2.trans (mul_le_mul_of_nonneg_left y (by norm_num))

theorem five_compactness (k : ℤ) (p : 0 < δ) :
    PhysicalCompact k ↔ FiveBound k.natAbs δ := by
  rw [clover_compactness k p,five_iff_clover]

variable {B : Set Period} {D : ∀ n, Set (Locations n)}

theorem five_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ FiveBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [clover_construction k u v b f p,five_iff_clover]

/-! ## What follows without a compactness hypothesis -/

/-- The existing signed concentration estimate controls a^24 times
the scaled eight-point reading. No separation gain is used here. -/
lemma coarse_test (k : ℤ) (p : Label) {ρ : ℝ} (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), a^24 * ‖test k p (smallCube ρ a)‖ ≤ C := by
  let L : Period := fun _ => 4*ρ
  let w := smallCube ρ
  let e := (Fintype.equivFin Vertex).symm
  have h : L ∈ sizes := fun _ => mul_pos (by norm_num) r
  have y : Tendsto w (𝓝[>] (0:ℝ)) (approach thermalNode L) := cube_limit r
  have t := vertices_limit h e (fun a => endpoint (w a)) y (endpoint_limit h y)
  obtain ⟨V,K,_,b⟩ := word_hot k (fun _ => p)
    (show (vertices L e (fun _ => 1/8)).1 ∈ sizes from h) 0
  refine ⟨|K| * 4^24,?_⟩
  filter_upwards [t.eventually b,seed_spacing] with a z g
  have u : (w a).a = a := g
  have l := z.value _ (cell_in _)
  rw [← curve_read,show 3 * Fintype.card Vertex = 24 by rw [vertex_count]] at l
  have q : 0 < a := u ▸ (w a).pos
  have m : a * scaleCount (w a) ≤ 4 := by
    have j := (le_div_iff₀ (count_positive (w a))).mp (step_bound (w a))
    rwa [u] at j
  rw [test,full_read k p _ _ e]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ a^24)).trans ?_
  change a^24 * (K * scaleCount (w a)^24) ≤ _
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (mul_nonneg q.le
    (count_positive (w a)).le) m 24) (by positivity) (abs_nonneg _)

/-- The bound currently available loses 24 powers compared with
the compactness criterion. It holds for every sufficiently small a. -/
theorem coarse_five (k : ℤ) {ρ : ℝ} (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), five k (smallCube ρ a) ≤ C * a^8 := by
  obtain ⟨A,b⟩ := coarse_test k (Cyclic.diag 0) r
  obtain ⟨B,c⟩ := coarse_test k mixed01 r
  refine ⟨16*((A+B)/4^8),?_⟩
  filter_upwards [b,c,seed_spacing] with a u v g
  refine (five_comparison k ρ a).2.trans ?_
  rw [total_eq k a ρ g,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := add_le_add u v
  rw [← mul_add] at h
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 4^8))
      (by positivity : 0 ≤ a^8))

/-! ## A comparison of unnormalized integrals -/

def weighted (β : ℝ) (k : ℤ) (F : Field N → ℂ) :=
  ∫ U, density β k U * F U ∂prior N

lemma partition_ne (b : 0 ≤ β) (k : ℤ) (N : Shape) : Z N β k ≠ 0 := by
  intro h
  have y := normalized (N:=N) b k 1
  simp [expectation,h] at y

lemma weighted_eq (b : 0 ≤ β) (k : ℤ) (F : Field N → ℂ) :
    weighted β k F = Z N β k * expectation β k F :=
  (mul_div_cancel₀ _ (partition_ne b k N)).symm

/-- No centerings or division by a partition function occur inside
this integral. Each of the five weights includes its determinant. -/
def numerator (k : ℤ) (p : Label) (o : Mesh 1) :=
  weighted (beta 1 o.a) k (fun U => ∏ v ∈ face,
    let z := site (endpoint o) v
    let w := site (endpoint o) (flip 2 v)
    weighted (beta 1 o.a) k (fun V =>
      (baseY z p U - baseY z p V) * (baseY w p U - baseY w p V)))

theorem numerator_eq (k : ℤ) (p : Label) (o : Mesh 1) :
    numerator k p o = Z o.sides (beta 1 o.a) k ^ 5 * copies k p o := by
  simp only [numerator,weighted_eq (beta_pos o).le,prod_mul_distrib,prod_const,
    face_count,expect_factor,copies,differencePair]
  ring

def joint (k : ℤ) (o : Mesh 1) :=
  numerator k (Cyclic.diag 0) o + numerator k mixed01 o

theorem joint_norm (k : ℤ) (o : Mesh 1) (h : Interior (endpoint o)) :
    ‖joint k o‖ = ‖Z o.sides (beta 1 o.a) k‖^5 * five k o := by
  have e := Complex.nonneg_iff.mp
    (add_nonneg (copies_nonneg k (Cyclic.diag 0) o h) (copies_nonneg k mixed01 o h))
  have u : copies k (Cyclic.diag 0) o + copies k mixed01 o = (five k o : ℂ) :=
    Complex.ext rfl e.2.symm
  rw [joint,numerator_eq,numerator_eq,← mul_add,norm_mul,norm_pow,u,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ five k o from e.1)]

/-- The norm is taken after all five signed integrations. -/
def IntegralBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    let o := smallCube (1/(q:ℝ)) a
    ‖joint k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^5 * (C * a^32)

theorem integral_iff_five (k : ℤ) (δ : ℝ) : IntegralBound k δ ↔ FiveBound k δ := by
  have e (a C : ℝ) (o : Mesh 1) (h : Interior (endpoint o)) :
      ‖joint k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^5 * (C * a^32) ↔ five k o ≤ C * a^32 := by
    rw [joint_norm k o h,mul_le_mul_iff_right₀
      (pow_pos (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)) 5)]
  unfold IntegralBound FiveBound
  simp only [smallCube,e _ _ _ (endpoint_interior _ _)]

theorem integral_compactness (k : ℤ) (p : 0 < δ) :
    PhysicalCompact k ↔ IntegralBound k.natAbs δ := by
  rw [five_compactness k p,integral_iff_five]

theorem integral_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ IntegralBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [five_construction k u v b f p,integral_iff_five]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end
