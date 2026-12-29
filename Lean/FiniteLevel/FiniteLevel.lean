import SingleThree
import MassThreshold
import ElementaryScore

/-!
# A finite sequence of approximate doublings at fixed Chern–Simons level

The implication below is conditional. Neither the initial estimate nor the
translated-trace recurrence for the interacting regulator is asserted here.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab Five.Exterior.OneSquare InfiniteBox
variable {r l J : ℕ} {q δ ε T S : ℝ} {E : ℕ → ℝ}

/-- Only the first r+1 positive moments of the terminal transfer list are used. -/
def Readout (l r : ℕ) (o : Mesh S) (b : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, UnitList w ∧
    (∀ m : ℕ, 0 < m → m ≤ r+1 →
      Slab.rawMoment 1 l o m = ((mass w)⁻¹)^m * moments w m) ∧
    (∑' i, w (i+r)) ≤ b

theorem raw_le {o : Mesh S} {b : ℝ} (v : Readout l r o b) : rawExterior 1 l r o ≤ b := by
  obtain ⟨w,a,c,d⟩ := v
  have i := mass_one a
  have p := one_pos.trans_le i
  have x : rawExterior 1 l r o = (mass w)⁻¹ ^ (r+1) * u w (r+1) := by
    rw [rawExterior,u,← scale_input]
    exact coefficient_agree _ c
  have f : 1 ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have g := (le_mul_of_one_le_left (u_nn a (r+1)) f).trans (upper_draw a r)
  have n : 0 ≤ b := (tsum_nonneg fun j => a.nn (j+r)).trans d
  rw [x,inv_pow,inv_mul_le_iff₀ (pow_pos p _),pow_succ]
  exact g.trans ((mul_le_mul_of_nonneg_right d (pow_nonneg p.le r)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left i (mul_nonneg n (pow_nonneg p.le r))]))


/-- E may have a different witness on each mesh. Only entries up to J matter. -/
def Chain (E : ℕ → ℝ) (start δ : ℝ) (J : ℕ) : Prop :=
  E 0 ≤ start ∧ (∀ j, j ≤ J → 0 ≤ E j) ∧ (∀ j, j < J → E (j+1) ≤ (E j)^2 + δ)

variable {p : ℝ}

/-- A doubly exponential bound down to an error floor. -/
theorem estimate (hp : 0 < p) (i : p ≤ 1) (he : 0 < ε) (small : ε ≤ p)
    (v : Chain E (p*q) ((1-p)*ε) J) (j : ℕ) (hj : j ≤ J) :
    E j ≤ max ε (p * q^(2^j)) := by
  induction j with
  | zero =>
    simp only [pow_zero,pow_one]
    exact v.1.trans (le_max_right _ _)
  | succ j ih =>
    have a := ih (by omega)
    have n := v.2.1 j (by omega)
    have s := v.2.2 j hj
    have w : (E j)^2 ≤ p * max ε (p * q^(2^(j+1))) := by
      rcases le_max_iff.mp a with x | x
      · calc
          _ ≤ ε^2 := pow_le_pow_left₀ n x _
          _ ≤ p * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right small he.le
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le
      · refine (pow_le_pow_left₀ n x 2).trans ?_
        rw [pow_succ 2 j,pow_mul,mul_pow,sq p,mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le
    have u := le_max_left ε (p * q^(2^(j+1)))
    nlinarith only [w,s,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr i)]

def AtDepth (l r : ℕ) (S T start δ : ℝ) (J : ℕ) : Prop :=
  ∃ᶠ o in shapeFilter S ((2:ℝ)^J*T) (2,2),
    ∃ E : ℕ → ℝ, Chain E start δ J ∧ Readout l r o (E J)

/-- A single finite depth and positive error allowance work for all levels
at a given rank and initial margin. No uniformity in the rank is claimed. -/
theorem finite_level (hr : 0 < r) (hp : 0 < p) (ip : p < 1) (hq : 0 < q) (iq : q < 1) :
    ∃ (J : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (l : ℕ) (S T : ℝ), 0 < S → 0 < T →
      AtDepth l r S T (p*q) δ J →
        ThermalBound.Scalar l r ∧ Constructed l ∧
          (0 < Elementary.score l → Survives l ∧ 0 < Mass.gap l ∧ Decay l (Mass.gap l)) := by
  obtain ⟨e,u,v⟩ := one_size hr
  let ε := min p e
  have he : 0 < ε := lt_min hp u
  have f := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le iq).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  obtain ⟨J,j⟩ := (f.eventually (gt_mem_nhds he)).exists
  have z : p * q^(2^J) ≤ ε :=
    (mul_le_of_le_one_left (pow_nonneg hq.le _) ip.le).trans (le_of_lt j)
  refine ⟨J,(1-p)*ε,mul_pos (sub_pos.mpr ip) he,?_⟩
  intro l S T hs ht h
  have ss : ThermalBound.Scalar l r := by
    refine (v l S hs).mp ⟨(2:ℝ)^J*T,by positivity,?_⟩
    apply h.mono
    rintro o ⟨E,a,d⟩
    exact (raw_le d).trans ((estimate hp ip.le he (min_le_left _ _) a J le_rfl).trans
      ((max_le le_rfl z).trans (min_le_right _ _)))
  refine ⟨ss,construct ss,fun b => ?_⟩
  have y := (Elementary.three_iff ss).mpr b
  exact ⟨y,Mass.gap_pos ss y,(Mass.threshold ss y).mpr le_rfl⟩


open InfiniteBox.Elementary

/-- Difference of the two magnetic readings at separations 1/m and 2/m.
The positions in upright are half-separations. -/
def contrast (l : ℕ) (m : ℝ) :=
  ((plane l (upright diagonal (1/(2*m)))).re -
   (plane l (upright diagonal (1/m))).re) / m^6

theorem magnetic (s : ThermalBound.Scalar l r) {m : ℝ} (hm : 0 < m)
    (h : contrast l m ≠ 0) : Survives l := by
  by_contra w
  have c : Constant l := (constant_iff s).mpr w
  have a := atom_upper diagonal (u:=clock (1/(2*m))) (by rw [clock_two]; positivity)
  have b := atom_upper diagonal (u:=clock (1/m)) (by rw [clock_two]; positivity)
  have y : plane l (upright diagonal (1/(2*m))) = plane l (upright diagonal (1/m)) :=
    c.equal (upright diagonal (1/(2*m))).labels (pair_inj a a) (pair_inj b b)
  exact h (by rw [contrast,y,sub_self,zero_div])

/-- The leading two-separation difference from the proposed large-level formula. -/
def leading : ℝ := 3/(2*π^2) * (4*exp (-2) - (9/64)*exp (-4))

theorem leading_pos : 0 < leading := by
  have v : exp (-4) < exp (-2) := exp_lt_exp.mpr (by norm_num)
  have h : 0 < 4*exp (-2) - (9/64)*exp (-4) := by
    linarith only [v,exp_pos (-4)]
  exact mul_pos (by positivity) h

/-- Only a one-sided bound on the difference is needed at one level. -/
theorem fixed_magnetic (s : ThermalBound.Scalar l r) {m : ℝ} (hm : 0 < m)
    (b : leading / 2 ≤ contrast l m) :
    Constructed l ∧ Survives l ∧ 0 < Mass.gap l ∧ Decay l (Mass.gap l) := by
  have h := magnetic s hm (ne_of_gt ((half_pos leading_pos).trans_le b))
  exact ⟨construct s,h,Mass.gap_pos s h,(Mass.threshold s h).mpr le_rfl⟩

/-- N = Z₁²/Z₂ and D = Z₁ Z₃/Z₂² - 1 at successive cutoffs.
Require a moment representation and a coarse defect bound only for a
putative crossing, not a summable bound for successive changes in N. -/
structure Control (r : ℕ) (N D : ℕ → ℝ) : Prop where
  start : N 0 ≤ (r:ℝ) + 1/4
  step : ∀ j, N j ≤ (r:ℝ) + 1/4 → N (j+1) ≤ N j + 1/2
  strip : ∀ j, (r:ℝ) + 1/4 < N j → N j ≤ (r:ℝ) + 3/4 →
    16 * N j * D j < 1 ∧
    ∃ (w : ℕ → ℝ) (V : ℝ), Five.Moments w (N j) V ∧ D j = exp V - 1


/-- A one-sided logarithmic bound suffices. After inserting log N = 2 F₁ - F₂,
all local volume terms cancel before the cutoff comparison. -/
theorem control_of_logs {N D : ℕ → ℝ}
    (start : N 0 ≤ (r:ℝ) + 1/4)
    (repr : ∀ j, ∃ (w : ℕ → ℝ) (V : ℝ), Five.Moments w (N j) V ∧ D j = exp V - 1)
    (step : ∀ j, N j ≤ (r:ℝ) + 1/4 →
      log (N (j+1)) - log (N j) ≤ 1/(2*((r:ℝ)+1)))
    (small : ∀ j, D j ≤ 1/(16*((r:ℝ)+1))) : Control r N D := by
  refine ⟨start,?_,?_⟩
  · intro j b
    obtain ⟨_,_,a,_⟩ := repr j
    obtain ⟨_,_,c,_⟩ := repr (j+1)
    have h := add_one_le_exp (log (N j) - log (N (j+1)))
    rw [exp_sub,exp_log a.positive,exp_log c.positive,le_div_iff₀ c.positive] at h
    have p := (le_div_iff₀ (by positivity : 0 < 2*((r:ℝ)+1))).mp (step j b)
    have v := mul_le_mul_of_nonneg_right p c.positive.le
    have y := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*((r:ℝ)+1) by positivity)
    by_contra! k
    have z := mul_lt_mul_of_pos_left k (show 0 < 2*(r:ℝ)+1 by positivity)
    linarith only [b,v,y,z]
  · intro j _ b
    refine ⟨?_,repr j⟩
    obtain ⟨_,_,a,_⟩ := repr j
    have v := mul_le_mul_of_nonneg_left (small j)
      (show 0 ≤ 16*N j by exact mul_nonneg (by norm_num) a.positive.le)
    refine v.trans_lt ?_
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [b]

theorem no_crossing {N D : ℕ → ℝ} (h : Control r N D) (j : ℕ) :
    N j ≤ (r:ℝ) + 1/4 := by
  induction j with
  | zero => exact h.start
  | succ j ih =>
    by_contra! b
    have t : N (j+1) ≤ (r:ℝ) + 3/4 := by linarith only [ih,h.step j ih]
    obtain ⟨a,w,V,m,v⟩ := h.strip _ b t
    obtain ⟨d,_,z⟩ := m.count
    rw [← v] at z
    have i := abs_le.mp z
    rcases le_or_gt d r with x | x
    · linarith only [i.1,a,b,show (d:ℝ) ≤ r by exact_mod_cast x]
    · have g : (r:ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt x
      linarith only [i.2,a,t,g]

def countOn (l : ℕ) (o : Mesh S) : ℝ := (Slab.rawMoment 1 l o 2)⁻¹
def defectOn (l : ℕ) (o : Mesh S) : ℝ :=
  Slab.rawMoment 1 l o 3 / (Slab.rawMoment 1 l o 2)^2 - 1

/-- A second route. Start the count estimate at a coarse mesh.
The tight defect estimate need only hold along a subsequence. -/
theorem refinement (hr : 0 < r) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (l : ℕ) (S R : ℝ), 0 < S → 0 < R →
      ∀ o : ℕ → Mesh S, Tendsto o atTop (shapeFilter S R (2,2)) →
      Control r (countOn l ∘ o) (defectOn l ∘ o) →
      (∃ᶠ j in atTop, defectOn l (o j) ≤ ξ) →
      ThermalBound.Scalar l r ∧ Constructed l ∧
        (∀ m : ℝ, 0 < m → contrast l m ≠ 0 →
          Survives l ∧ 0 < Mass.gap l ∧ Decay l (Mass.gap l)) := by
  obtain ⟨B,b,v⟩ := ((eventually_gt_atTop 0).and (three_exact hr)).exists
  have hb : 0 < 1/(2*B) := by positivity
  refine ⟨(1/(2*B))^2,by positivity,?_⟩
  intro l S R hs hR o ho u y
  have s : ThermalBound.Scalar l r := by
    refine (v l S hs).mp ⟨R,hR,(r:ℝ)+3/4,by linarith,?_⟩
    apply ho.frequently
    apply y.mono
    intro j a
    have c : countOn l (o j) ≤ (r:ℝ)+1/4 := no_crossing u j
    have d := Real.sqrt_le_sqrt a
    rw [Real.sqrt_sq hb.le] at d
    have x := mul_le_mul_of_nonneg_left d b.le
    rw [show B * (1/(2*B)) = 1/2 by field_simp] at x
    change countOn l (o j) + B*√(defectOn l (o j)) ≤ _
    linarith only [c,x]
  refine ⟨s,construct s,?_⟩
  intro m hm e
  have h := magnetic s hm e
  exact ⟨h,Mass.gap_pos s h,(Mass.threshold s h).mpr le_rfl⟩

#print axioms raw_le
#print axioms estimate
#print axioms finite_level
#print axioms magnetic
#print axioms leading_pos
#print axioms fixed_magnetic
#print axioms control_of_logs
#print axioms no_crossing
#print axioms refinement

end YMCS.Marked.FiniteLevel
