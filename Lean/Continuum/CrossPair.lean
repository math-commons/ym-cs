import CrossBoxes

/-!
# A single signed integral for the six rectangular pair tests

Reflection supplies a plus or minus sign for each label. Combining
the signed terms before taking a norm loses no information.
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


variable {q : ℕ} {o : Mesh 1} {δ : ℝ}

lemma signed_pair (k : ℤ) (p : Label) (b : PairBox q o) :
    parity 2 p * pairValue k p o = (‖pairValue k p o‖ : ℂ) := by
  let d := ⌊(1/(q:ℝ))/o.a⌋₊
  have e : (o.sides 2).val = 4*d+22 := b.2
  have u : (o.sides 2).val = Plane.gap (2*d+9) 0 := by
    unfold Plane.gap Plane.panelWidth
    omega
  have m : LinkRP.margin (2*d+9+1) 2 (pole o) := by
    unfold LinkRP.margin pole
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have a := early_center (beta 1 o.a) k
    ((LeafTest.curvature o.a (beta 1 o.a) p).supported (panel_cut u) m)
  change Early _ ((LeafTest.curvature o.a (beta 1 o.a) p).centered _ _ _) at a
  rw [LeafTest.curvature_eq] at a
  have y : 0 ≤ parity 2 p * pairValue k p o := by
    rw [pairValue,← diameter_inner]
    exact a.pos (beta_pos o).le k
  have v : ‖parity 2 p‖ = 1 := by unfold parity; split <;> simp
  have w := pos_real_norm y
  rw [norm_mul,v,one_mul] at w
  exact Complex.ext w.symm (Complex.nonneg_iff.mp y).2.symm

lemma centered_double {N : Shape} {β : ℝ} (b : 0 ≤ β) (k : ℤ) {F G : Field N → ℂ}
    (f : Continuous F) (g : Continuous G) (x : expectation β k F = 0)
    (y : expectation β k G = 0) :
    expectation β k (fun U => expectation β k (fun V =>
      (F U - F V) * (G U - G V))) =
    2 * expectation β k (fun V => F V * G V) := by
  let z := expectation β k (fun V => F V * G V)
  have v (U) : expectation β k (fun V => (F U - F V) * (G U - G V)) =
      F U * G U - -z := by
    rw [sub_neg_eq_add]
    exact mean_product b k f g x y _ _
  simp only [v]
  have h : Continuous (fun U => F U * G U) := f.mul g
  rw [← lin_sub _ _ h continuous_const,normalized b,sub_neg_eq_add,two_mul]

def pairIntegral (k : ℤ) (p : Label) (o : Mesh 1) :=
  weighted (beta 1 o.a) k (fun U => weighted (beta 1 o.a) k (fun V =>
    (baseY (pole o) p U - baseY (pole o) p V) *
    (baseY (reflectSite (pole o)) p U - baseY (reflectSite (pole o)) p V)))

theorem pair_integral_eq (k : ℤ) (p : Label) (o : Mesh 1) :
    pairIntegral k p o = Z o.sides (beta 1 o.a) k ^ 2 * ((o.a:ℂ)^8 / 8) * pairValue k p o := by
  let F := localQ o.a (beta 1 o.a) k p (pole o)
  let G := localQ o.a (beta 1 o.a) k p (reflectSite (pole o))
  let P : Fin 2 → Label := fun _ => p
  have f : Continuous F := signal_cont k P (pairAtPole o) 0
  have g : Continuous G := signal_cont k P (pairAtPole o) 1
  have d := centered_double (beta_pos o).le k f g (signal_null k P (pairAtPole o) 0)
    (signal_null k P (pairAtPole o) 1)
  have u : pairValue k p o = expectation (beta 1 o.a) k (fun U => F U * G U) := by
    simp only [pairValue,localRead,prodMean,Fin.prod_univ_two,pairAtPole,Matrix.cons_val_zero,
      Matrix.cons_val_one,F,G]
  simp only [pairIntegral,weighted_eq (beta_pos o).le,bare_sub o k,
    mul_mul_mul_comm ((o.a:ℂ)^4/4) _ ((o.a:ℂ)^4/4),expect_factor,u]
  unfold F G at d
  rw [d]
  unfold F G
  ring


def signedIntegral (k : ℤ) (o : Mesh 1) :=
  ∑ p : Label, parity 2 p * pairIntegral k p o

theorem signed_eq (k : ℤ) (b : PairBox q o) :
    signedIntegral k o = Z o.sides (beta 1 o.a) k ^ 2 * ((o.a:ℂ)^8/8) * (pairTotal k o : ℂ) := by
  rw [signedIntegral,pairTotal,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun p _ => by rw [pair_integral_eq,mul_left_comm,signed_pair k p b]

theorem signed_size (k : ℤ) (b : PairBox q o) :
    ‖signedIntegral k o‖ = ‖Z o.sides (beta 1 o.a) k‖^2 * (o.a^8/8 * pairTotal k o) := by
  have y : 0 ≤ pairTotal k o := sum_nonneg fun p _ => norm_nonneg _
  rw [signed_eq k b,norm_mul,norm_mul,norm_pow,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg o.pos.le,Complex.norm_real,Real.norm_of_nonneg y,mul_assoc]
  norm_num

def PairBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ, ∀ o : Mesh 1, o.a = a → PairBox q o →
    ‖signedIntegral k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * (C * a^8)

lemma signed_le (k : ℤ) (b : PairBox q o) (C : ℝ) :
    ‖signedIntegral k o‖ ≤ ‖Z o.sides (beta 1 o.a) k‖^2 * (C * o.a^8) ↔
      pairTotal k o ≤ 8*C := by
  rw [signed_size k b,mul_le_mul_iff_right₀
    (pow_pos (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)) 2),
    div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
  rw [show C * o.a^8 * 8 = o.a^8 * (8*C) by ring,mul_le_mul_iff_right₀ (pow_pos o.pos 8)]

theorem pair_bound_iff (k : ℤ) (δ : ℝ) : PairBound k δ ↔ PairGrid k δ := by
  constructor
  · intro h
    refine h.mono fun q a => ?_
    obtain ⟨C,c⟩ := a
    exact ⟨8*C,c.mono fun t f o e b => (signed_le k b C).mp (e.symm ▸ f o e b)⟩
  intro h
  refine h.mono fun q a => ?_
  obtain ⟨C,c⟩ := a
  refine ⟨C/8,c.mono fun t f o e b => ?_⟩
  subst t
  rw [signed_le k b,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact f o rfl b

end YMCS.Marked.XJ.Match.Cross.Gram.Board
