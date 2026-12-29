import CrossCompare

/-!
# From a signed block calculation to the rectangle test

Downstream example for section 2 of the QED3 projects note. This proves
the algebra and summation implications. It assumes the grouped scale
estimates and makes no claim that the Wilson integral satisfies them.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.BlockStep
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

/-- The coefficients of 1, x, y and xy for a single unnormalized
integration, with x² = y² = 0. -/
structure Coeff where
  mass : ℂ
  left : ℂ
  right : ℂ
  both : ℂ

def merge (u v : Coeff) : Coeff :=
  ⟨u.mass + v.mass, u.left + v.left, u.right + v.right, u.both + v.both⟩

def connected (u : Coeff) := u.mass*u.both - u.left*u.right

def single (u v : Coeff) := u.left*v.mass - u.mass*v.left

def double (u v : Coeff) :=
  u.both*v.mass + u.mass*v.both - u.left*v.right - u.right*v.left

theorem exchange (u v : Coeff) :
    single u v = -single v u ∧ double u v = double v u := by
  unfold single double
  constructor <;> ring

theorem split (u v : Coeff) :
    double u v * (u.mass*v.mass) =
      connected u * v.mass^2 + connected v * u.mass^2 +
        single u v * (u.right*v.mass - u.mass*v.right) := by
  unfold double connected single
  ring

/-- Each input can split into an accepted and a rejected integral.
This identity requires no divisions or positivity conditions. -/
theorem gather (u x v y : Coeff) :
    double (merge u x) (merge v y) = double u v + double u y + double x v + double x y := by
  simp only [double,merge]
  ring

theorem same_exterior (u : Coeff) : single u u = 0 ∧ double u u = 2*connected u := by
  unfold single double connected
  constructor <;> ring

def observed {ι : Type} (s : Finset ι) (w x y : ι → ℂ) : Coeff :=
  ⟨∑ i ∈ s, w i, ∑ i ∈ s, w i*x i, ∑ i ∈ s, w i*y i, ∑ i ∈ s, w i*x i*y i⟩

theorem product_rule {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (w x y : ι → ℂ) (v a b : κ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, w i*v j*(x i-a j)*(y i-b j) =
      double (observed s w x y) (observed t v a b) := by
  simp only [double,observed,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {C d z a P : ℝ} {J : ℕ}

/-- The index h counts how many dyadic steps remain until the terminal
scale. A separation exponent strictly greater than six gives z < 1. -/
structure Estimate (C d z a P : ℝ) (J : ℕ) (price loss term : ℕ → ℝ) : Prop where
  last : d ≤ 2^J * a
  start : price 0 ≤ C*a
  nonneg : ∀ j ≤ J, 0 ≤ price j
  loss_pos : ∀ j < J, 0 ≤ loss j
  budget : ∑ j ∈ range J, loss j ≤ C
  contract : ∀ j < J, 8*price (j+1) ≤ (1+loss j)*price j
  grouped : ∀ h ≤ J, term h ≤ C * price (J-h)^2 * (z/64)^h
  total : P ≤ ∑ h ∈ range (J+1), term h

variable {price loss term : ℕ → ℝ}

lemma transported (b : Estimate C d z a P J price loss term)
    {j : ℕ} (l : j ≤ J) :
    8^j * price j ≤ Real.exp (∑ i ∈ range j, loss i) * (C*a) := by
  induction j with
  | zero => simpa using b.start
  | succ j ih =>
    have u : j < J := l
    have e := b.loss_pos j u
    rw [sum_range_succ,Real.exp_add,mul_comm (Real.exp _),mul_assoc]
    calc
      8^(j+1)*price (j+1) = 8^j*(8*price (j+1)) := by ring
      _ ≤ 8^j*((1+loss j)*price j) := mul_le_mul_of_nonneg_left (b.contract j u) (by positivity)
      _ = (1+loss j)*(8^j*price j) := by ring
      _ ≤ _ := mul_le_mul (by simpa [add_comm] using Real.add_one_le_exp (loss j))
        (ih u.le) (mul_nonneg (by positivity) (b.nonneg j u.le)) (Real.exp_pos _).le

lemma price_bound (b : Estimate C d z a P J price loss term) (c : 0 ≤ C) (p : 0 < a) (r : 0 < d)
    {h : ℕ} (u : h ≤ J) :
    price (J-h) ≤ 8^h * (Real.exp C * C / d^3) * a^4 := by
  have l := transported b (Nat.sub_le J h)
  have s : ∑ i ∈ range (J-h), loss i ≤ C :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le J h))
      (fun i e _ => b.loss_pos i (mem_range.mp e))).trans b.budget
  have y := l.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr s) (by positivity))
  have m : d^3 ≤ 8^J * a^3 := by
    refine (pow_le_pow_left₀ r.le b.last 3).trans_eq ?_
    rw [mul_pow,← pow_mul,mul_comm J,pow_mul]
    norm_num
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    price (J-h)*d^3 ≤ price (J-h)*(8^J*a^3) :=
      mul_le_mul_of_nonneg_left m (b.nonneg _ (Nat.sub_le ..))
    _ = (8^(J-h)*price (J-h)) * (8^h*a^3) := by
      rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel u]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right y (by positivity : (0:ℝ) ≤ 8^h*a^3)).trans_eq (by ring)

def coefficient (C d z : ℝ) := C * (Real.exp C * C / d^3)^2 * (1-z)⁻¹

theorem pair_power (b : Estimate C d z a P J price loss term)
    (c : 0 ≤ C) (r : 0 < d) (u : 0 ≤ z) (v : z < 1) (p : 0 < a) :
    P ≤ coefficient C d z * a^8 := by
  let K := Real.exp C * C / d^3
  have h (i : ℕ) (e : i ∈ range (J+1)) : term i ≤ (C*K^2*a^8)*z^i := by
    have l := Nat.le_of_lt_succ (mem_range.mp e)
    have f := pow_le_pow_left₀ (b.nonneg (J-i) (Nat.sub_le ..)) (price_bound b c p r l) 2
    refine (b.grouped i l).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left f c) (by positivity)).trans_eq ?_)
    rw [mul_pow,mul_pow,← pow_mul,mul_comm i,pow_mul,div_pow z]
    rw [show (8:ℝ)^2 = 64 by norm_num]
    unfold K
    field_simp
  have g : ∑ i ∈ range (J+1), z^i ≤ (1-z)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-z),geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg u _)
  have y := b.total.trans (sum_le_sum h)
  rw [← mul_sum] at y
  exact y.trans ((mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by
    unfold coefficient K
    ring))

def Grouped (k : ℤ) (δ : ℝ) :=
  ∀ i j : ℕ, 0 < i → 0 < j → ∃ᶠ q : ℕ in atTop,
    ∃ C d z : ℝ, 0 ≤ C ∧ 0 < d ∧ 0 ≤ z ∧ z < 1 ∧
      ∀ᶠ a in schedule δ, ∀ o : Mesh 1, o.a = a → PairBox q o →
        (o.sides 0).val = sideIndex i a → (o.sides 1).val = sideIndex j a →
          ∃ J price loss term, Estimate C d z a (pairMagnitude k o) J price loss term

theorem fixed_pairs {k : ℤ} {δ : ℝ} (h : Grouped k δ) : FixedPairs k δ := by
  intro i j e f
  refine (h i j e f).mono fun q y => ?_
  obtain ⟨C,d,z,c,r,u,v,l⟩ := y
  refine ⟨coefficient C d z,?_⟩
  filter_upwards [l] with a b o g m x w
  obtain ⟨J,price,loss,term,t⟩ := b o g m x w
  subst a
  have p := pair_power t c r u v o.pos
  rw [pairMagnitude,div_le_iff₀ (pow_pos
    (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)) 2),mul_comm] at p
  exact p

theorem construction (k : ℤ) {g R δ : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (d : SampleLists D) (p : 0 < δ)
    (h : Grouped k.natAbs δ) (c : RelativeTwins k.natAbs δ 1)
    (s : ThreeLimits k.natAbs δ B D) : FixedTorusLimit g k R := by
  refine (ratio_construction k u v b d p (by decide : 0 < 1)).mpr ⟨⟨fixed_pairs h,?_⟩,s⟩
  simpa using c

#print axioms exchange
#print axioms split
#print axioms gather
#print axioms same_exterior
#print axioms product_rule
#print axioms transported
#print axioms price_bound
#print axioms pair_power
#print axioms fixed_pairs
#print axioms construction

end YMCS.Marked.XJ.Match.Cross.Gram.Board.BlockStep
