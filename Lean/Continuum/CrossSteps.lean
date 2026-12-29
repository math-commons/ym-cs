import CrossCopies

/-!
# Comparing nearby scheduled cutoffs

The compactness estimate needs only an upper bound on increases.
For identifying distinct subsequences use distances in the complex
plane. The summability assumptions here are sufficient conditions.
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

variable {δ : ℝ} {k : ℤ}

/-- The first midpoint in the upper half of the cell M = 2^d. -/
def rung (δ : ℝ) (d : ℕ) :=
  midSpacing δ (2^d) (2 * midCount δ (2^d))

def parentIndex (a : ℝ) := Nat.log 2 ⌊a⁻¹⌋₊ - 1

def parent (δ a : ℝ) := rung δ (parentIndex a)

lemma count_at_power (δ : ℝ) (d : ℕ) : 0 < midCount δ (2^d) := by
  unfold midCount
  exact Nat.ceil_pos.mpr (by positivity)

lemma rung_floor (δ : ℝ) (d : ℕ) : ⌊(rung δ d)⁻¹⌋₊ = 2^d := by
  have h (m J : ℕ) (p : 0 < m) (t : 0 < J) :
      ⌊(4 / (4*(m:ℝ)-2 + ((↑(2*J:ℕ):ℝ)+1/2)/J))⁻¹⌋₊ = m := by
    rw [inv_div]
    push_cast
    have v : 1 ≤ (J:ℝ) := by exact_mod_cast t
    have u : 0 < (J:ℝ) := by positivity
    have y : (2:ℝ) ≤ (2*J+1/2)/(J:ℝ) := (le_div_iff₀ u).mpr (by linarith)
    have z : (2*(J:ℝ)+1/2)/(J:ℝ) < 3 := (div_lt_iff₀ u).mpr (by linarith)
    have q : 0 < (m:ℝ) := by positivity
    apply (Nat.floor_eq_iff (by linarith)).mpr
    constructor <;> linarith
  exact h _ _ (by positivity) (count_at_power δ d)

lemma index_rung (δ : ℝ) (d : ℕ) : parentIndex (rung δ (d+1)) = d := by
  rw [parentIndex,rung_floor,Nat.log_pow (by decide : 1 < 2)]
  rfl

theorem rung_tends (δ : ℝ) : Tendsto (rung δ) atTop (schedule δ) := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
  · have z : Tendsto (fun d : ℕ => 4 * (↑(2^d : ℕ):ℝ) - 2) atTop atTop := by
      refine tendsto_atTop.mpr fun c => ?_
      filter_upwards [y.eventually (eventually_ge_atTop ((c+2)/4))] with d h
      change (c+2)/4 ≤ (↑(2^d : ℕ):ℝ) at h
      linarith
    apply tendsto_nhdsWithin_iff.mpr
    have b : Tendsto (fun d : ℕ => 4 * (↑(2^d : ℕ):ℝ) - 2 +
        ((↑(2*midCount δ (2^d):ℕ):ℝ)+1/2)/midCount δ (2^d)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) z
    exact ⟨tendsto_const_nhds.div_atTop b,(b.eventually (eventually_gt_atTop 0)).mono fun _ g =>
      div_pos (by norm_num) g⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d h
  have u := count_at_power δ d
  exact ⟨2^d,le_self_pow₀ (by decide) (by omega),_,by omega,rfl⟩

theorem index_tends (δ : ℝ) : Tendsto parentIndex (schedule δ) atTop := by
  have t : Tendsto (fun a : ℝ => ⌊a⁻¹⌋₊) (schedule δ) atTop :=
    (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero).mono_left inf_le_left
  refine tendsto_atTop.mpr fun d => ?_
  filter_upwards [t.eventually (eventually_ge_atTop (2^(d+1)))] with a g
  have v := Nat.le_log_of_pow_le (by decide : 1 < 2) g
  unfold parentIndex
  omega

/-- The rise of f from a coarser scheduled sample can be bounded
one-sidedly, with no control over the decreases. -/
def Rise (δ : ℝ) (f : ℝ → ℝ) :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ a in schedule δ, f a ≤ f (parent δ a) + c (parentIndex a)

lemma Rise.bounded {f : ℝ → ℝ} (v : Rise δ f) :
    ∃ C : ℝ, ∀ᶠ a in schedule δ, f a ≤ C := by
  obtain ⟨c,s,h⟩ := v
  let g := f ∘ rung δ
  have b : ∀ᶠ d in atTop, g (d+1) ≤ g d + c d := by
    filter_upwards [((rung_tends δ).comp (tendsto_add_atTop_nat 1)).eventually h] with d u
    simpa only [Function.comp_apply,parent,index_rung,g] using u
  obtain ⟨n,t⟩ := eventually_atTop.1 b
  let B := g n - ∑ i ∈ range n, c i
  have z (d : ℕ) (y : n ≤ d) : g d ≤ B + ∑ i ∈ range d, c i := by
    induction d, y using Nat.le_induction with
    | base => unfold B; rw [sub_add_cancel]
    | succ d y ih =>
      rw [sum_range_succ,← add_assoc]
      exact (t d y).trans (add_le_add_left ih _)
  refine ⟨B + ((∑' i, c i)+1),?_⟩
  have w := s.hasSum.tendsto_sum_nat
  filter_upwards [h,(index_tends δ).eventually (eventually_ge_atTop n),
    ((w.comp (tendsto_add_atTop_nat 1)).comp (index_tends δ)).eventually
      (gt_mem_nhds (lt_add_one (∑' i, c i)))] with a u y l
  change (∑ i ∈ range (parentIndex a + 1), c i) < _ at l
  rw [sum_range_succ] at l
  refine u.trans ((add_le_add_left (z _ y) _).trans ?_)
  rw [add_assoc]
  exact add_le_add_right l.le _

def Nearby (δ : ℝ) (F : ℝ → ℂ) :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ a in schedule δ,
    dist (F (parent δ a)) (F a) ≤ c (parentIndex a)

theorem Nearby.converges {F : ℝ → ℂ} (v : Nearby δ F) :
    ∃ z, Tendsto F (schedule δ) (𝓝 z) := by
  obtain ⟨c,s,h⟩ := v
  let g := F ∘ rung δ
  have b : CauchySeq g := by
    apply cauchySeq_of_summable_dist
    refine s.of_norm_bounded_eventually_nat ?_
    filter_upwards [((rung_tends δ).comp (tendsto_add_atTop_nat 1)).eventually h] with d u
    rw [Real.norm_of_nonneg dist_nonneg]
    simpa only [Function.comp_apply,parent,index_rung,g] using u
  obtain ⟨z,u⟩ := cauchySeq_tendsto_of_complete b
  refine ⟨z,Metric.tendsto_nhds.mpr fun ε p => ?_⟩
  have y := half_pos p
  filter_upwards [h,(s.tendsto_atTop_zero.comp (index_tends δ)).eventually (gt_mem_nhds y),
    Metric.tendsto_nhds.mp (u.comp (index_tends δ)) _ y] with a w l r
  refine (dist_triangle _ (F (parent δ a)) _).trans_lt ?_
  rw [dist_comm (F a)]
  exact (add_lt_add (w.trans_lt l) r).trans_eq (add_halves ε)

/-- A dimensionless ratio. The numerator is the sum of the two signed
five-copy integrals, with the norm outside the integrals. -/
def ratio (k : ℤ) (q : ℕ) (a : ℝ) :=
  let o := smallCube (1/(q:ℝ)) a
  ‖joint k o‖ / (‖Z o.sides (beta 1 o.a) k‖^5 * a^32)

def StepBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, Rise δ (fun a => Real.log (1 + ratio k q a))

theorem StepBound.integral (t : StepBound k δ) : IntegralBound k δ := by
  refine t.mono fun q v => ?_
  obtain ⟨C,c⟩ := v.bounded
  refine ⟨Real.exp C,?_⟩
  have y : ∀ᶠ a in schedule δ, 0 < a :=
    (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).filter_mono inf_le_left
  filter_upwards [c,y] with a h b
  let o := smallCube (1/(q:ℝ)) a
  let z := ‖Z o.sides (beta 1 o.a) k‖^5
  have u : 0 < z := pow_pos (norm_pos_iff.mpr (partition_ne (beta_pos o).le k _)) _
  have e : 0 ≤ ratio k q a := div_nonneg (norm_nonneg _) (mul_pos u (pow_pos b 32)).le
  have g := (Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg zero_lt_one e)).mp h
  have l : ratio k q a ≤ Real.exp C := (le_add_of_nonneg_left zero_le_one).trans g
  change ‖joint k o‖ ≤ z * (Real.exp C * a^32)
  rw [mul_left_comm]
  exact (div_le_iff₀ (mul_pos u (pow_pos b 32))).mp l

variable {B : Set Period} {D : ∀ n, Set (Locations n)}

def StepLimits (k : ℤ) (δ : ℝ) (B : Set Period) (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    Nearby δ (preset k P L A)

theorem StepLimits.limits (v : StepLimits k δ B D) : ScheduledLimits k δ B D :=
  fun n t P L h b A z => (v n t P L h b A z).converges

theorem step_compactness (k : ℤ) (p : 0 < δ) (t : StepBound k.natAbs δ) :
    PhysicalCompact k :=
  (integral_compactness k p).mpr t.integral

/-- A sufficient route by summable comparison with the coarser sample.
Both error sequences may depend on the observable under consideration. -/
theorem step_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : StepBound k.natAbs δ) (y : StepLimits k.natAbs δ B D) :
    FixedTorusLimit g k R :=
  (integral_construction k u v b f p).mpr ⟨t.integral,y.limits⟩

lemma ratio_eq (k : ℤ) (q : ℕ) (a : ℝ) :
    ratio k q a = five k (smallCube (1/(q:ℝ)) a) / a^32 := by
  let o := smallCube (1/(q:ℝ)) a
  have h : Interior (endpoint o) := endpoint_interior _ _
  have u := pow_ne_zero 5 (norm_ne_zero_iff.mpr (partition_ne (beta_pos o).le k o.sides))
  change ‖joint k o‖ / (‖Z o.sides (beta 1 o.a) k‖^5 * a^32) = _
  rw [joint_norm k o h,mul_div_mul_left _ _ u]

theorem parent_tends (δ : ℝ) : Tendsto (parent δ) (schedule δ) (schedule δ) :=
  (rung_tends δ).comp (index_tends δ)

/-- The chosen parent is coarser by a factor between 3/2 and 4. -/
theorem parent_spacing (δ : ℝ) :
    ∀ᶠ a in schedule δ, 3/2*a < parent δ a ∧ parent δ a < 4*a := by
  have y : ∀ᶠ a in schedule δ, 0 < a :=
    (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).filter_mono inf_le_left
  filter_upwards [y,(parent_tends δ).eventually y,(index_tends δ).eventually
    (eventually_ge_atTop 2)] with a h u d
  let b := parent δ a
  let m := ⌊a⁻¹⌋₊
  let i := parentIndex a
  have t : Nat.log 2 m = i+1 := by
    change 2 ≤ Nat.log 2 m - 1 at d
    change Nat.log 2 m = Nat.log 2 m - 1 + 1
    omega
  have p : m ≠ 0 := by intro g; rw [g] at t; simp at t
  have l := Nat.pow_log_le_self 2 p
  have r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [t,pow_succ] at l
  rw [t,pow_succ,pow_succ] at r
  have w : 4 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) d
  have f : ⌊b⁻¹⌋₊ = 2^i := rung_floor _ _
  have g : (2^i:ℝ) ≤ b⁻¹ ∧ b⁻¹ < 2^i+1 := by
    exact_mod_cast (Nat.floor_eq_iff (inv_pos.mpr u).le).mp f
  have j : (m:ℝ) ≤ a⁻¹ ∧ a⁻¹ < (m:ℝ)+1 :=
    (Nat.floor_eq_iff (inv_pos.mpr h).le).mp rfl
  have v : 2^i*2 ≤ (m:ℝ) := by exact_mod_cast l
  have z : (m:ℝ)+1 ≤ 2^i*2*2 := by exact_mod_cast r
  have c : (4:ℝ) ≤ 2^i := by exact_mod_cast w
  have n : 3 * b⁻¹ < 2 * a⁻¹ ∧ a⁻¹ < 4 * b⁻¹ := by constructor <;> linarith
  change 0 < b at u
  change 3/2*a < b ∧ b < 4*a
  field_simp at n
  constructor <;> linarith

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end
