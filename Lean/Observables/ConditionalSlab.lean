import CrossLocalRate

/-!
# Conditional estimates for a full finite band

The comparison uses the signed single-slice expectation. Only its
replicated exponential moment uses the pure Wilson law. The trial effect
may be a positive contraction of trace at most r, including an average of
local projections. No lower bound on the splitting in its range is used.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid Strip.Cutoff
open Torus.Bridge.Chart
open YMCS.Marked.XJ.Match.Cross.Gram.Board
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist

variable {r n : ℕ} {X Y w a : ℕ → ℝ} {t M ε s b κ K : ℝ}
variable {N : Shape} {β : ℝ} {k : ℤ} {F : Torus.Field N → ℝ}

/-- Diagonal entries of a positive contraction in descending transfer order.
A finite panel is padded by zeros. -/
structure TrialWeights (a : ℕ → ℝ) (r : ℕ) : Prop where
  unit : ∀ i, a i ∈ Set.Icc (0:ℝ) 1
  cost : ∀ n, ∑ i ∈ range n, a i ≤ r

lemma trial_sum (h : TrialWeights a r) (p : ∀ i, 0 ≤ w i) (d : Antitone w)
    (u : r ≤ n) : ∑ i ∈ range n, a i * w i ≤ ∑ i ∈ range r, w i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le u
  have l : ∑ i ∈ range r, a i * w i ≤
      ∑ i ∈ range r, (w i - w r + a i*w r) := by
    refine sum_le_sum fun i hi => ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h.unit i).2)
      (sub_nonneg.mpr (d (mem_range.mp hi).le))]
  have v : ∑ i ∈ range m, a (r+i) * w (r+i) ≤ ∑ i ∈ range m, a (r+i) * w r :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d (Nat.le_add_right r i)) (h.unit _).1
  have z := h.cost (r+m)
  rw [sum_range_add] at z ⊢
  refine (add_le_add l v).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right z (p r)]

/-- The loss is a fraction of the trace of the complete slab, with no
unknown top eigenvalue in the denominator. -/
def TrialLoss (w : ℕ → ℝ) (r : ℕ) (ε : ℝ) :=
  ∃ (a : ℕ → ℝ) (n : ℕ), TrialWeights a r ∧ r ≤ n ∧
    (1-ε) * (∑' i, w i) ≤ ∑ i ∈ range n, a i * w i

lemma TrialLoss.head (v : TrialLoss w r ε) (p : ∀ i, 0 ≤ w i) (d : Antitone w) :
    (1-ε) * (∑' i, w i) ≤ ∑ i ∈ range r, w i := by
  obtain ⟨_,_,h,u,l⟩ := v
  exact l.trans (trial_sum h p d u)

theorem TrialLoss.monotone (v : TrialLoss w r ε) (p : ∀ i, 0 ≤ w i) (d : ε ≤ b) :
    TrialLoss w r b := by
  obtain ⟨a,n,h,u,l⟩ := v
  exact ⟨a,n,h,u,(mul_le_mul_of_nonneg_right (sub_le_sub_left d 1) (tsum_nonneg p)).trans l⟩

/-- A logarithmic price κ per slice and an upper bound for the normalized
Wilson pressure suffice. The tilt inside wilsonTilt is squared. -/
theorem replicated_loss (p : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 2).val)
    (c : Continuous F) (u : PlaneRead F) (j : 0 < s)
    (e : partitionRatioSq N β k ≤ exp ((N 2).val * κ))
    (l : wilsonTilt β (planeSum (fun U => s/2*F U)) ≤ exp ((N 2).val*s*b)) :
    readReal β k F ≤ b + κ/s := by
  have i : 0 < ((N 2).val:ℝ) := by exact_mod_cast (N 2).pos
  have q := plane_wilson (F:=fun U => s/2*F U) p k h (continuous_const.mul c : Continuous (fun U => s/2*F U))
    (fun U V a => congrArg (s/2 * ·) (u U V a))
  have y : 0 ≤ wilsonTilt β (planeSum (fun U => s/2*F U)) := by
    unfold wilsonTilt
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg (Torus.gauge_pos _ _).le
      (sq_nonneg _)) (Conditional.norm_pos N β).le
  have v := q.trans (mul_le_mul e l y (exp_pos _).le)
  rw [real_mul,← exp_add,exp_le_exp] at v
  apply le_of_mul_le_mul_left _ i
  apply le_of_mul_le_mul_left _ j
  rw [mul_left_comm s _ (b + κ/s),mul_add s, mul_div_cancel₀ _ j.ne']
  linarith only [v]

variable {f : ℝ → ℝ} {W : ℕ → ℕ → ℝ} {u : ℕ → ℝ}

theorem trial_limit (d : Strip.Cutoff.Data f W) (h : HeatList f X)
    (p : 0 < t) (e : Tendsto u atTop (𝓝 t))
    (v : ∃ᶠ i in atTop, TrialLoss (Strip.Cutoff.power (W i) (u i)) r ε) :
    rest X r t ≤ ε * exp (f t) := by
  have a := (d.trace h p e).2
  have b := tendsto_pi_nhds.mp (d.ordered h)
  have l := tendsto_finsetSum (range r) (fun j _ => (b j).rpow e (.inr p))
  have m : (1-ε) * exp (f t) ≤ ∑ j ∈ range r, X j ^ t := by
    apply le_of_tendsto_of_tendsto_of_frequently (a.const_mul (1-ε)) l
    refine (v.and_eventually (e.eventually (lt_mem_nhds p))).mono ?_
    rintro i ⟨q,j⟩
    exact q.head (fun _ => rpow_nonneg (d.nn _ _) _)
      (fun _ _ c => rpow_le_rpow (d.nn _ _) (d.down i c) (le_of_lt j))
  linarith only [m,h.sides r p]

lemma rest_fraction (h : HeatList f X) (p : 0 < t)
    (v : rest X r t ≤ ε * exp (f t)) : fraction X r t ≤ ε := by
  have l := one_pos.trans_le (mass_one (thermal_list h p))
  rw [fraction,div_le_iff₀ l,tail,thermal_mass h p]
  simp only [thermal,tsum_div_const]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right v (rpow_nonneg (h.1 _) _)

lemma rest_exclusion (h : HeatList f X) (p : 0 < t) (j : 0 ≤ ε)
    (v : rest X r t ≤ ε * exp (f t)) (q : ε < 1)
    (l : ε*r ≤ (1-ε)*exp (-M*t)) : Above X r M := by
  have a : ∑ i ∈ range r, X i ^ t ≤ r * X 0 ^ t := by
    refine (sum_le_sum (s:=range r) (g:=fun _ => X 0 ^ t) (fun i _ =>
      rpow_le_rpow (h.1 i) (h.2.1 (Nat.zero_le i)) p.le)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  have b : (1-ε)*exp (f t) ≤ r * X 0 ^ t := by linarith only [h.sides r p,v,a]
  apply transfer_test h p
  rw [thermal,div_le_iff₀ (rpow_pos_of_pos h.top _)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr q)
  linarith only [mul_le_mul_of_nonneg_left ((h.rest_lower r p).trans v) (sub_pos.mpr q).le,
    mul_le_mul_of_nonneg_left b j,mul_le_mul_of_nonneg_right l (rpow_nonneg (h.1 0) t)]

variable {L L' : ℝ → ℝ}

/-- Differential form of the entropy estimate for a log moment generating
function. The derivatives only have to be controlled through the chosen tilt. -/
structure EntropyControl (L L' : ℝ → ℝ) (K s : ℝ) : Prop where
  zero : L 0 = 0
  diff : ∀ x ∈ Set.Icc 0 s, HasDerivAt L (L' x) x
  cost : ∀ x ∈ Set.Ioc 0 s, x*L' x - L x ≤ K*x^2*L' x

theorem EntropyControl.pressure (h : EntropyControl L L' K s) (p : 0 < s)
    (q : K*s < 1) (a : L' 0 ≤ b) :
    L s ≤ s*(b/(1-K*s)) := by
  let G := fun x => L x / x - K * L x
  let g := fun x => (L' x * x - L x * 1) / x^2 - K*L' x
  have d (x : ℝ) (u : x ∈ Set.Ioc 0 s) : HasDerivAt G (g x) x := by
    have v := h.diff x (Set.Ioc_subset_Icc_self u)
    exact (v.fun_div (hasDerivAt_id' x) u.1.ne').fun_sub (v.const_mul K)
  have bnd : AntitoneOn G (Set.Ioc 0 s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Ioc _ _)
      (fun x u => (d x u).continuousAt.continuousWithinAt)
      (fun x u => (d x (interior_subset u)).hasDerivWithinAt)
    intro x u
    have l := interior_subset u
    unfold g
    rw [sub_nonpos,div_le_iff₀ (pow_pos l.1 _)]
    linarith only [h.cost x l]
  have e := h.diff 0 ⟨le_rfl,p.le⟩
  have v : Tendsto G (𝓝[>] 0) (𝓝 (L' 0)) := by
    have y := e.tendsto_slope_zero_right.sub
      ((e.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).const_mul K)
    simp only [h.zero,zero_add,sub_zero,smul_eq_mul,mul_zero] at y
    exact y.congr fun x => by simp [G,div_eq_inv_mul]
  have u : G s ≤ L' 0 := by
    apply ge_of_tendsto v
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with x i j
    exact bnd ⟨i,le_of_lt j⟩ ⟨p,le_rfl⟩ (le_of_lt j)
  have w := u.trans a
  unfold G at w
  rw [sub_le_iff_le_add,div_le_iff₀ p] at w
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr q)]
  linarith only [w]

/-- A conditional variance bound sets the slope at the origin. The
coefficient K comes from the entropy bound on the same squared norm. -/
theorem conditional_pressure {bias C energy : ℝ} (h : EntropyControl L L' K s)
    (p : 0 < s) (q : K*s < 1) (v : L' 0 - bias ≤ C * energy) :
    L s ≤ s*((bias + C*energy)/(1-K*s)) :=
  h.pressure p q (by linarith only [v])

variable {ξ C D A : ℝ}

/-- A trial effect is tested against the full ordered list. The comparison
allows an explicit finite-panel error ξ. The upper envelope L can be taken
from a uniform conditional calculation for each time colour. -/
def SliceTrial (w : ℕ → ℝ) (r : ℕ) (N : Shape) (β : ℝ) (k : ℤ) (ε : ℝ) :=
  ∃ (F : Torus.Field N → ℝ) (ξ κ s A C D K : ℝ) (L L' : ℝ → ℝ),
    0 ≤ β ∧ 4 ≤ (N 2).val ∧ Continuous F ∧ PlaneRead F ∧
    TrialLoss w r (readReal β k F + ξ) ∧
    partitionRatioSq N β k ≤ exp ((N 2).val * κ) ∧
    0 < s ∧ K*s < 1 ∧ EntropyControl L L' K s ∧ L' 0 - A ≤ C*D ∧
    wilsonTilt β (planeSum (fun U => s/2*F U)) ≤ exp ((N 2).val * L s) ∧
    (A+C*D)/(1-K*s) + κ/s + ξ ≤ ε

theorem SliceTrial.bound (p : ∀ i, 0 ≤ w i) (v : SliceTrial w r N β k ε) :
    TrialLoss w r ε := by
  obtain ⟨F,ξ,κ,s,A,C,D,K,L,L',g,n,c,u,y,e,j,q,h,l,o,b⟩ := v
  have a := conditional_pressure h j q l
  have m := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (N 2).val)
  rw [← mul_assoc] at m
  have t := replicated_loss g k n c u j e (o.trans (exp_le_exp.mpr m))
  exact y.monotone p ((add_le_add_left t ξ).trans b)

/-- The tilted pressure can also be estimated by a single scalar
inequality without any differentiability of an envelope. -/
theorem direct_trial (p : ∀ i, 0 ≤ w i) (g : 0 ≤ β) (h : 4 ≤ (N 2).val)
    (c : Continuous F) (u : PlaneRead F) (j : 0 < s)
    (v : TrialLoss w r (readReal β k F + ξ))
    (e : partitionRatioSq N β k ≤ exp ((N 2).val * κ))
    (l : wilsonTilt β (planeSum (fun U => s/2*F U)) ≤ exp ((N 2).val*s*b)) :
    TrialLoss w r (b + κ/s + ξ) :=
  v.monotone p (add_le_add_left (replicated_loss g k h c u j e l) ξ)

variable {g x y R : ℝ} {P : Period → ℝ} {α priceList : ℕ → ℝ}

theorem trial_gap (d : Strip.Cutoff.Data f W) (h : HeatList f X)
    (p : 0 < t) (e : Tendsto u atTop (𝓝 t))
    (v : ∃ᶠ i in atTop, TrialLoss (Strip.Cutoff.power (W i) (u i)) r ε)
    (j : 0 ≤ ε) (q : ε < 1) (l : ε*r ≤ (1-ε)*exp (-M*t)) :
    fraction X r t ≤ ε ∧ Above X r M := by
  have a := trial_limit d h p e v
  exact ⟨rest_fraction h p a,rest_exclusion h p j a q l⟩

/-- Same spacings, time rounding and calibrated panels as the strip limit.
The nonnegative determinant price and trial effect must be checked on
the same subsequence of meshes. -/
theorem conditional_slab (a : Profile α priceList g k P) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (c : 0 < R) (b : 0 < x) (d : 0 < y) (z : 0 < t)
    (T : Tower α priceList g k R x y)
    (h : HeatList (fun t => box P R t x y) X)
    (v : ∃ᶠ i in atTop, SliceTrial (Strip.Cutoff.power (T.list i) (reading α R t i)) r
      (raster (t*R) (x*R) (y*R) α 1 i) (beta g (α i)) k ε)
    (j : 0 ≤ ε) (q : ε < 1) (l : ε*r ≤ (1-ε)*exp (-M*t)) :
    fraction X r t ≤ ε ∧ Above X r M := by
  have w := T.data a p e c b d
  exact trial_gap w h z (reading_limit p e c z)
    (v.mono fun i f => f.bound fun _ => rpow_nonneg (w.nn i _) _) j q l

#print axioms trial_sum
#print axioms TrialLoss.head
#print axioms TrialLoss.monotone
#print axioms replicated_loss
#print axioms trial_limit
#print axioms rest_fraction
#print axioms rest_exclusion
#print axioms EntropyControl.pressure
#print axioms conditional_pressure
#print axioms SliceTrial.bound
#print axioms direct_trial
#print axioms trial_gap
#print axioms conditional_slab

end YMCS.Five.Exterior.Slab
