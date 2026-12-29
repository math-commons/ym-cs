import IntervalNewton

/-!
# Continuation in physical time for limits of priced marked slabs
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}


def gapForecast (f : ℝ → ℂ) (r d : ℝ) (n : ℕ) :=
  forecast n (fun i => f (r+((2*n+i:ℕ):ℝ)*d))

/-- Any strictly positive reserve r works. The constant can depend on r,
but is uniform in the interpolation order and in the empty step size. -/
def Extendible (f : ℝ → ℂ) :=
  ∀ r, 0 < r → ∃ K : ℝ, ∀ d, 0 < d → ∀ n : ℕ, 0 < n →
    ‖f (r+((5*n:ℕ):ℝ)*d) - gapForecast f r d n‖^2 ≤ K*((1/2)^n)^2

lemma Extendible.recover (h : Extendible f) (a : 0 < r) (b : r < t) :
    Tendsto (fun n : ℕ => gapForecast f r ((t-r)/(5*n)) n) atTop (𝓝 (f t)) := by
  obtain ⟨K,v⟩ := h r a
  have q := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).pow 2
  have y := (q.const_mul K).sqrt
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero,Real.sqrt_zero] at y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have g := v ((t-r)/(5*n)) (by have := sub_pos.mpr b; positivity) n hn
  rw [show r+((5*n:ℕ):ℝ)*((t-r)/(5*n)) = t by
    push_cast
    field_simp
    ring] at g
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le g

lemma same_forecast (h : ∀ s, 0 < s → s < t → f s = g s) (a : 0 < r)
    (b : r < d) (e : 4*d+r < 5*t) (n : ℕ) (hn : 0 < n) :
    gapForecast f r ((d-r)/(5*n)) n = gapForecast g r ((d-r)/(5*n)) n := by
  unfold gapForecast forecast
  apply sum_congr rfl
  intro i hi
  have v : 0 < (d-r)/(5*n) := div_pos (sub_pos.mpr b) (by positivity)
  have y : ((2*n+i:ℕ):ℝ) ≤ 4*n := by
    have := mem_range.mp hi
    exact_mod_cast (by omega : 2*n+i ≤ 4*n)
  apply congrArg (_ * ·)
  apply h
  · positivity
  have z := mul_le_mul_of_nonneg_right y v.le
  have m : 4*n*((d-r)/(5*n)) = 4*(d-r)/5 := by field_simp
  linarith only [z,e,m]

theorem interval_step (a : Extendible f) (b : Extendible g) (p : 0 < t)
    (h : ∀ s, 0 < s → s < t → f s = g s) :
    ∀ s, 0 < s → s < 9/8*t → f s = g s := by
  intro s z u
  by_cases v : s < t
  · exact h s z v
  have w : 0 < t/4 := by positivity
  have e : t/4 < s := by linarith
  apply tendsto_nhds_unique_of_eventuallyEq (a.recover w e) (b.recover w e)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact same_forecast h w e (by linarith only [p,u]) n hn

theorem interval_unique (a : Extendible f) (b : Extendible g) (p : 0 < t)
    (h : ∀ s, 0 < s → s < t → f s = g s) : ∀ s, 0 < s → f s = g s := by
  have e (n : ℕ) : ∀ s, 0 < s → s < (9/8)^n*t → f s = g s := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact interval_step a b (by positivity) ih
  intro s z
  have v := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 9/8)).atTop_mul_const p
  obtain ⟨n,j⟩ := (v.eventually (eventually_gt_atTop s)).exists
  exact e n s z j

def gapArm (v : Tendsto (fun i => (w i).a) H (𝓝 0)) (p : 0 < r) : Arm w H where
  len i := blocks r (w i) + 1
  big i := by have := blocks_pos r (w i); omega
  size := r
  pos := p
  reaches := by
    have h := (block_length (r:=w) v p).add v
    rw [add_zero] at h
    exact h.congr fun i => by push_cast; ring

variable {T U V : Arm w H} {m : α → ℕ} {W : α → Input → ℂ}

def slabReading (k : ℤ) (T U V : Arm w H) (m : α → ℕ) (W : α → Input → ℂ)
    (i : α) (s : ℕ) :=
  normalTrace (beta 1 (w i).a) k (T.len i) (U.len i) (V.len i) (m i+s) (W i)

/-- A subsequential physical reading with the partition weight included.
Only the empty time length is changed. -/
structure SlabLimit (k : ℤ) (T U V : Arm w H) (m : α → ℕ)
    (W : α → Input → ℂ) (f : ℝ → ℂ) : Prop where
  small : Tendsto (fun i => (w i).a) H (𝓝 0)
  estimate : ∃ D : ℝ, ∀ᶠ i in H, ∃ c ≤ D,
    Estimate (beta 1 (w i).a) k (T.len i) (U.len i) (V.len i) (m i) (W i) c
  reaches : ∀ S : Arm w H, Tendsto (fun i => slabReading k T U V m W i (S.len i)) H (𝓝 (f S.size))

def gapSample (R D : Arm w H) (a : ℕ) : Arm w H where
  len i := R.len i + a*D.len i
  big i := (R.big i).trans (Nat.le_add_right _ _)
  size := R.size + (a:ℝ)*D.size
  pos := add_pos_of_pos_of_nonneg R.pos (mul_nonneg (Nat.cast_nonneg _) D.pos.le)
  reaches := by
    refine (R.reaches.add (D.reaches.const_mul (a:ℝ))).congr fun i => ?_
    push_cast
    ring

theorem SlabLimit.extendible [H.NeBot] (a : SlabLimit k T U V m W f) : Extendible f := by
  intro r hr
  let R := gapArm a.small hr
  obtain ⟨D,g⟩ := a.estimate
  obtain ⟨c,x⟩ := arm_limit T R U V a.small k
  refine ⟨D*Real.exp c ^ 2,?_⟩
  intro d hd n _
  let B := gapArm a.small hd
  let u := fun (i : α) (j : ℕ) => slabReading k T U V m W i (R.len i+(2*n+j)*B.len i)
  let z := fun (i : α) => slabReading k T U V m W i (R.len i+5*n*B.len i)
  have p : Tendsto z H (𝓝 (f (r+((5*n:ℕ):ℝ)*d))) := a.reaches (gapSample R B (5*n))
  have q : Tendsto (fun i => forecast n (u i)) H (𝓝 (gapForecast f r d n)) := by
    unfold gapForecast forecast
    exact tendsto_finsetSum _ fun j _ =>
      (a.reaches (gapSample R B (2*n+j))).const_mul _
  have y := ((x.rexp.const_mul ((1/2)^n)).pow 2).const_mul D
  rw [show D*Real.exp c ^ 2*((1/2)^n)^2 = D*((1/2)^n*Real.exp c)^2 by ring]
  refine le_of_tendsto_of_tendsto ((p.sub q).norm.pow 2) y ?_
  filter_upwards [g] with i t
  obtain ⟨c₀,b,h⟩ := t
  have e := integral_forecast h (beta_pos _).le
    (lt_of_lt_of_le (by decide : 0 < 2) (T.big i))
    (lt_of_lt_of_le (by decide : 0 < 2) (R.big i)) (B.len i) n
  exact e.trans (mul_le_mul_of_nonneg_right b (sq_nonneg _))

#print axioms Extendible.recover
#print axioms same_forecast
#print axioms interval_step
#print axioms interval_unique
#print axioms SlabLimit.extendible

end YMCS.Marked.XJ.Match.GapContinuation
