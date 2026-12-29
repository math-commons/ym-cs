import MatchContinuum

/-!
# Ward contractions on a fixed rectangular three-torus

The weight may have complex phase. The conditional cancellations below belong
to the pure gauge comparison law. Only after spatial replication do we return
to the signed expectation. See `spatial_gain` and `spatial_products`.
-/

/-! ## Integration -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def weigh (A B : Field N → ℝ) := ∫ U, A U * B U ∂prior N

def density0 (β : ℝ) (P : Field N → ℝ) (U : Field N) := gauge β U * P U

lemma wt_nonneg (p : ∀ U, 0 ≤ P U) (q : ∀ U, 0 ≤ Q U) : 0 ≤ weigh P Q :=
  integral_nonneg fun U => mul_nonneg (p U) (q U)

lemma weigh_const (P : Field N → ℝ) (r : ℝ) :
    weigh P (fun _ => r) = r * weigh P 1 := by
  simp only [weigh,Pi.one_apply,mul_one,integral_mul_const,mul_comm r]

lemma weigh_scale (P Q : Field N → ℝ) (r : ℝ) :
    weigh P (fun U => r * Q U) = r * weigh P Q := by
  rw [weigh,weigh,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun U => by ring)

lemma weigh_add {A : Field N → ℝ} (a : Continuous A) (p : Continuous P) (q : Continuous Q) :
    weigh A (fun U => P U + Q U) = weigh A P + weigh A Q := by
  simp only [weigh,mul_add]
  exact integral_add (int_real (a.mul p)) (int_real (a.mul q))

lemma weigh_le {A : Field N → ℝ} (a : Continuous A) (b : ∀ U, 0 ≤ A U)
    (p : Continuous P) (q : Continuous Q) (h : ∀ U, P U ≤ Q U) :
    weigh A P ≤ weigh A Q :=
  integral_mono (int_real (show Continuous (fun U => A U * P U) from a.mul p))
    (int_real (show Continuous (fun U => A U * Q U) from a.mul q))
    (fun U => mul_le_mul_of_nonneg_left (h U) (b U))
end YMCS.Marked.XJ.Match.Ward
end
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma real_density (b : ∀ U, 0 ≤ P U) (β : ℝ) (U : Field N) : 0 ≤ density0 β P U :=
  mul_nonneg (gauge_pos ..).le (b U)

lemma density_cont (h : Continuous P) (β : ℝ) : Continuous (density0 β P) :=
  (gauge_continuous β).mul h
end YMCS.Marked.XJ.Match.Ward
end
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma algebra4 {X Y : ℝ} (h : |Y| ≤ T) :
    (Y + X)^4 ≤ X^4 + 4*(X^3*Y) + 8*T^2*X^2 + 3*T^4 := by
  have g : Y^2 ≤ T^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Y) h 2
  have d : Y^4 ≤ T^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) g _
  linarith only [sq_nonneg (X*Y - Y^2),mul_le_mul_of_nonneg_left g (sq_nonneg X),d]
end YMCS.Marked.XJ.Match.Ward
end
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
structure SpacedPosts (p q : Fin n → Site N) (i : Axis) : Prop where
  left : ∀ j k, j ≠ k → Clear (p j) i (p k)
  right : ∀ j k, j ≠ k → Clear (q j) i (q k)
  across : ∀ j k, Clear (p j) i (q k)

lemma product_weight (β : ℝ) (P X Y : Field N → ℝ) :
    weigh (density0 β (fun U => P U * Y U)) X =
      weigh (density0 β P) (fun U => X U * Y U) := by
  exact integral_congr_ae (.of_forall fun U => by dsimp only [density0];ring)

lemma weigh_one (β : ℝ) (P Y : Field N → ℝ) :
    weigh (density0 β (fun U => P U * Y U)) 1 = weigh (density0 β P) Y := by
  simp only [product_weight,Pi.one_apply,one_mul]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## TwoCosts -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
/-- Test a possibly signed perturbation by two nonnegative probes. -/
def part (neg : Bool) (x : ℝ) := if neg then max 0 (x-1) else max 0 (1-x)

lemma part_nonneg (neg : Bool) (x : ℝ) : 0 ≤ part neg x := by cases neg <;> exact le_max_left ..

lemma part_cont (neg : Bool) : Continuous (part neg) := by
  cases neg
  · exact continuous_const.max (continuous_const.sub continuous_id)
  exact continuous_const.max (continuous_id.sub continuous_const)

lemma part_diff (x : ℝ) : part false x - part true x = 1-x := by
  simp only [part,Bool.false_eq_true,if_false,if_true]
  rcases le_total x 1 with h|h
  · rw [max_eq_right (by linarith : 0 ≤ 1-x),max_eq_left (by linarith : x-1 ≤ 0),sub_zero]
  rw [max_eq_left (by linarith : 1-x ≤ 0),max_eq_right (by linarith : 0 ≤ x-1)]
  ring

def price (neg : Bool) (a : ℝ) := if neg then 4*a else 1+a

lemma price_pos (j : Bool) (p : 0 < a) : 0 < price j a := by
  unfold price;split <;> positivity

theorem parts_bound {A Z : Field N → ℝ} {v t : ℝ}
    (ca : Continuous A) (pa : ∀ U, 0 ≤ A U) (c : Continuous Z)
    (z : weigh A Z = 0)
    (s : weigh A (fun U => Z U ^ 2) ≤ v ^ 2 * weigh A 1)
    (r : weigh A (fun U => Z U ^ 4) ≤ 16*v^4 * weigh A 1)
    (b : a = (t*v)^2) (j : Bool) :
    weigh A (fun U => (part j (t * Z U))^2) ≤ (price j a)^2 * weigh A 1 := by
  have g : 0 ≤ weigh A 1 := wt_nonneg pa (fun _ => zero_le_one)
  cases j
  · apply le_trans (b:=weigh A (fun U => (1 + (-2*t)*Z U) + t^2 * Z U^2))
    · refine weigh_le ca pa (by have := part_cont false; fun_prop) (by fun_prop) ?_
      intro U
      simp only [part,Bool.false_eq_true,if_false]
      rcases le_total 0 (1-t*Z U) with y|y
      · rw [max_eq_right y]; exact le_of_eq (by ring)
      rw [max_eq_left y]
      linarith only [sq_nonneg (1-t*Z U)]
    rw [weigh_add ca (by fun_prop) (by fun_prop),weigh_add ca continuous_const (by fun_prop),
      weigh_scale,weigh_scale,weigh_const,z,b]
    simp only [price,Bool.false_eq_true,if_false]
    linarith only [mul_le_mul_of_nonneg_left s (sq_nonneg t),
      mul_nonneg (sq_nonneg (t*v)) g,mul_nonneg (show 0 ≤ (t*v)^4 by positivity) g]
  apply le_trans (b:=weigh A (fun U => t^4 * Z U^4))
  · refine weigh_le ca pa (by have := part_cont true;fun_prop) (by fun_prop) ?_
    intro U
    simp only [part,if_true,← mul_pow]
    rw [show (t * Z U)^4 = ((t * Z U)^2)^2 by ring]
    exact pow_le_pow_left₀ (le_max_left ..) (max_le (sq_nonneg _) (by nlinarith [sq_nonneg (t*Z U-1)])) _
  rw [weigh_scale,b]
  simp only [price,if_true]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ t^4 by positivity)]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Map -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def addrD (d : Axis) (s : ℤ) (b : Bool) (x : Site N) (i : Axis) : Site N :=
  fun j => if j = d then
    if b then (s : ZMod (N j).val) - 1 - x j - (if i = d then 1 else 0)
    else (s : ZMod (N j).val) + x j
    else x j

def backward (s : ℤ) (b : Bool) := if b then s else -s

lemma flip_sub {G : Type} [AddCommGroup G] (y x t : G) :
    y - (y - x - t) - t = x := by
  abel

lemma address_back (d : Axis) (s : ℤ) (b : Bool) (x : Site N) (i : Axis) :
    addrD d s b (addrD d (backward s b) b x i) i = x := by
  funext j
  by_cases h : j = d
  · subst j
    cases b
    · simp only [addrD,if_true,Bool.false_eq_true,if_false,backward,Int.cast_neg]
      exact add_neg_cancel_left _ _
    simp only [addrD,if_true,backward]
    exact flip_sub _ _ _
  simp only [addrD,if_neg h]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Action -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def actor (d : Axis) (s : ℤ) (b : Bool) (U : Field N) : Field N :=
  fun z => if b = true ∧ z.2 = d then (U (addrD d s b z.1 z.2,z.2))⁻¹
    else U (addrD d s b z.1 z.2,z.2)

lemma actor_back (d : Axis) (s : ℤ) (b : Bool) (U : Field N) :
    actor d (backward s b) b (actor d s b U) = U := by
  funext z
  simp only [actor,address_back]
  by_cases h : b = true ∧ z.2 = d
  · rw [if_pos h,if_pos h,inv_inv]
  rw [if_neg h,if_neg h]

lemma actor_cont (N : Shape) (d : Axis) (s : ℤ) (b : Bool) :
    Continuous (actor (N:=N) d s b) := by
  apply continuous_pi
  intro z
  simp only [actor]
  split <;> fun_prop

def stepBy (N : Shape) (d : Axis) (s : ℤ) : Site N := Pi.single d (s : ZMod (N d).val)

lemma actor_shift (d : Axis) (s : ℤ) :
    actor (N:=N) d s false = slide (stepBy N d s) := by
  funext U z
  simp only [actor,Bool.false_eq_true,false_and,if_false,slide]
  change U (_,z.2) = U (z.1 + stepBy N d s,z.2)
  congr 2
  funext j
  by_cases g : j = d
  · subst j; simp [stepBy,addrD,add_comm]
  simp [addrD,stepBy,g]

lemma actor_flip (d : Axis) (s : ℤ) :
    actor (N:=N) d s true = rotateLinks d ∘ pull ∘ slide (stepBy N d s) := by
  have e (x : Site N) (i : Axis) :
      addrD d s true x i = Reversal.start (root d x i) i + stepBy N d s := by
    by_cases h : i = d
    · subst i
      rw [root_stays]
      funext j
      by_cases g : j = d
      · subst j; simp [addrD,Reversal.start,rev,mirror,stepBy];abel
      simp [addrD,Reversal.start,rev,mirror,stepBy,g]
    rw [← advance_rev,root_step d h]
    funext j
    by_cases g : j = d
    · subst j; simp [addrD,rev,mirror,stepBy,h];abel
    simp [addrD,rev,mirror,stepBy,g]
  funext U z
  simp only [Function.comp_apply,actor,true_and,rotateLinks,rolled,maybeInv,pull,
    Pi.inv_apply,rearrange,slide,e]
  by_cases h : z.2 = d <;> simp only [h,if_true,if_false,inv_inv] <;> rfl
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Permute -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma actor_law (N : Shape) (d : Axis) (s : ℤ) (b : Bool) :
    MeasurePreserving (actor d s b) (prior N) (prior N) := by
  cases b
  · rw [actor_shift]; exact slide_law _
  rw [actor_flip]
  exact (rotate_law d).comp (Reversal.law.comp (slide_law _))

lemma actor_gauge (d : Axis) (s : ℤ) (b : Bool) (β : ℝ) (U : Field N) :
    gauge β (actor d s b U) = gauge β U := by
  have e : energy (slide (stepBy N d s) U) = energy U := by
    refine Fintype.sum_equiv (addr (stepBy N d s)) _ _ fun x => ?_
    simp only [face_slide]
  cases b
  · rw [actor_shift,Torus.gauge,Torus.gauge,e]
  rw [actor_flip,Function.comp_apply,Function.comp_apply,Torus.gauge,Torus.gauge,energy_mirror,energy_rev,e]

lemma pure_move (d : Axis) (s : ℤ) (b : Bool) (β : ℝ) (p : Continuous P) :
    (∫ U, gauge β U * P (actor d s b U) ∂prior N) =
    (∫ U, gauge β U * P U ∂prior N) := by
  let m := actor_law N d s b
  conv_rhs => rw [← m.map_eq,integral_map m.measurable.aemeasurable
    (show AEStronglyMeasurable (fun U => gauge β U * P U) (Measure.map (actor d s b) (prior N)) from
      (show Continuous (fun U => gauge β U * P U) from (gauge_continuous β).mul p).aestronglyMeasurable)]
  simp only [actor_gauge]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Stripe -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
abbrev Edge (N : Shape) := Site N × Axis
def sourceBand (d : Axis) (z : Edge N) :=
  (z.1 d).val ≤ 7 ∧ (z.2 = d → (z.1 d).val < 7)

def seat (u : Fin m × Bool) := 2*u.1.val + if u.2 then 1 else 0
def jumpBy (u : Fin m × Bool) : ℤ := ↑(16*(u.1.val + if u.2 then 1 else 0) : ℕ)
def bandAt (d : Axis) (u : Fin m × Bool) (z : Edge N) :=
  (z.1 d).val / 8 = seat u

lemma seat_inj : Function.Injective (seat (m:=m)) := by
  rintro ⟨a,_|_⟩ ⟨c,_|_⟩ <;> simp [seat] <;> intro h <;>
    first | (exact Fin.ext (by omega)) | omega

def forward (d : Axis) (u : Fin m × Bool) (z : Edge N) : Edge N :=
  (addrD d (jumpBy u) u.2 z.1 z.2,z.2)

lemma band_forward {d : Axis} (sz : (N d).val = 16*m)
    {z : Edge N} (h : sourceBand d z) (u : Fin m × Bool) :
    bandAt d u (forward d u z) := by
  rcases z with ⟨x,i⟩
  rcases u with ⟨k,_|_⟩
  · change (x d).val ≤ 7 ∧ _ at h
    have g : 16*k.val + (x d).val < (N d).val := by omega
    simp only [bandAt,forward,addrD,if_true,Bool.false_eq_true,if_false,jumpBy,seat,
      Int.cast_natCast,Nat.add_zero]
    rw [← ZMod.natCast_zmod_val (x d),← Nat.cast_add]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt g]
    omega
  change (x d).val ≤ 7 ∧ (i=d → (x d).val < 7) at h
  let j := if i=d then 1 else 0
  let t := 16*(k.val+1) - 1 - (x d).val - j
  have r : t < (N d).val := by unfold t;omega
  have e : addrD d (jumpBy (k,true)) true x i d = (t : ZMod (N d).val) := by
    have a : j ≤ 16*(k.val+1)-1-(x d).val := by unfold j;split <;> omega
    unfold t
    rw [Nat.cast_sub a,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    simp [addrD,jumpBy,j,Nat.cast_ite]
  change (addrD d (jumpBy (k,true)) true x i d).val / 8 = 2*k.val+1
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt r]
  unfold t j
  split <;> subst_vars <;> simp_all only [forall_const] <;> omega
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Tile -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def sqRead (N : Shape) (f : Chart.Probe) (U : Field N) := (f.f (input U)) ^ 2
lemma row_cast (N : Shape) (d : Axis) (u : Fin m × Bool) (x : Chart.Index) (i : Axis)
    (p : x d ≤ 7) (q : i = d → x d < 7) :
    (fun j => (atRow 7 u.1 u.2 d x i j : ZMod (N j).val)) =
    addrD d (jumpBy u) u.2 (N:=N) (fun j => (x j : ZMod (N j).val)) i := by
  funext j
  by_cases h : j = d
  · subst j
    rcases u with ⟨k,_|_⟩
    · simp [atRow,addrD,jumpBy];ring
    have a : (if i=d then 1 else 0 : ℕ) ≤ 7 - x d := by
      by_cases g : i=d
      · rw [if_pos g];exact Nat.le_sub_of_add_le (by rw [add_comm];exact q g)
      rw [if_neg g];exact Nat.zero_le _
    simp only [atRow,addrD,jumpBy,if_true,Nat.cast_add,Nat.cast_sub a,Nat.cast_sub p,
      Int.cast_natCast]
    simp [Nat.cast_ite]
    ring
  simp [atRow,addrD,h]

lemma sqRead_expand {d : Axis} {f : Chart.Probe} (h : block 7 d f) (U : Field N) :
    sqRead N (expand 7 d m f) U =
      ∏ u : Fin m × Bool, sqRead N f (actor d (jumpBy u) u.2 U) := by
  have eq (u : Fin m × Bool) :
      f.f (view 7 u.1 u.2 d (input U)) = f.f (input (actor d (jumpBy u) u.2 U)) := by
    apply h
    intro x i p q
    simp only [view,input,actor,row_cast N d u x i p q]
  simp only [sqRead,expand,← Fin.prod_univ_eq_prod_range,Fintype.prod_prod_type,
    Fintype.prod_bool,← prod_pow,mul_pow]
  apply prod_congr rfl
  intro k _
  rw [eq (k,false),eq (k,true),mul_comm]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Cost -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def Outside (S : Edge N → Prop) (P : Field N → ℝ) :=
  ∀ U V, (∀ z, ¬ S z → U z = V z) → P U = P V

/-- A conditional cost bound under the pure gauge measure. The spectator may read every link outside S. -/
structure Cond (β : ℝ) (S : Edge N → Prop) (F : Field N → ℝ) (C : ℝ) : Prop where
  cont : Continuous F
  pos : ∀ U, 0 ≤ F U
  pay : ∀ P : Field N → ℝ, Continuous P → (∀ U, 0 ≤ P U) → Outside S P →
    weigh (density0 β P) F ≤ C * weigh (density0 β P) 1

variable {S : Edge N → Prop} {C : ℝ} {ι : Type}

lemma cond_prod (c : 0 ≤ C) (B : ι → Edge N → Prop) (f : ι → Field N → ℝ)
    (h : ∀ u, Cond β (fun z => S z ∧ B u z) (f u) C)
    (sep : ∀ u v, v ≠ u → Outside (B u) (f v)) (s : Finset ι) :
    Cond β S (fun U => ∏ u ∈ s, f u U) (C^s.card) := by
  refine ⟨continuous_finsetProd _ (fun u _ => (h u).cont),
    fun U => prod_nonneg (fun u _ => (h u).pos U),?_⟩
  intro P pc pp po
  induction s using Finset.induction_on with
  | empty => simp;exact le_rfl
  | @insert u s us ih =>
    let Q (U : Field N) := P U * ∏ v ∈ s, f v U
    have qc : Continuous Q := pc.mul (continuous_finsetProd _ fun v _ => (h v).cont)
    have qp (U) : 0 ≤ Q U := mul_nonneg (pp _) (prod_nonneg (fun v _ => (h v).pos U))
    have qo : Outside (fun z => S z ∧ B u z) Q := by
      intro U V e
      refine congrArg₂ (· * ·) (po U V fun z t => e z fun a => t a.1) ?_
      exact prod_congr rfl fun v vs => sep u v (by rintro rfl;contradiction) U V
        (fun z t => e z fun a => t a.2)
    have a := (h u).pay Q qc qp qo
    rw [card_insert_of_notMem us,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih c)
    simpa only [weigh,density0,Q,Pi.one_apply,one_mul,mul_one,prod_insert us,
      mul_assoc,mul_left_comm,mul_comm] using a
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Carry -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {d : Axis} {f : Chart.Probe} {C : ℝ} {S : Edge N → Prop}

lemma inverse_out (u : Fin m × Bool) (P : Field N → ℝ)
    (sz : (N d).val = 16*m) (stable : ∀ z, S z → S (forward d u z))
    (a : Outside (fun z => S z ∧ bandAt d u z) P) :
    Outside (fun z => S z ∧ sourceBand d z)
      (fun U => P (actor d (backward (jumpBy u) u.2) u.2 U)) := by
  intro U V e
  apply a
  rintro ⟨x,i⟩ g
  let z : Edge N := (addrD d (backward (jumpBy u) u.2) u.2 x i,i)
  have h : forward d u z = (x,i) := by simp only [forward,z,address_back]
  have b : U z = V z := by
    apply e
    rintro ⟨s,t⟩
    apply g
    rw [← h]
    exact ⟨stable z s,band_forward sz t u⟩
  unfold z at b
  simp only [actor,b]

lemma carry (u : Fin m × Bool) (sz : (N d).val = 16*m)
    (stable : ∀ z, S z → S (forward d u z))
    (a : Cond β (fun z => S z ∧ sourceBand d z) Q C) :
    Cond β (fun z => S z ∧ bandAt d u z) (fun U => Q (actor d (jumpBy u) u.2 U)) C := by
  refine ⟨a.cont.comp (actor_cont ..),fun U => a.pos _,?_⟩
  intro P pc pp po
  let R (U : Field N) := P (actor d (backward (jumpBy u) u.2) u.2 U)
  have rc : Continuous R := pc.comp (actor_cont ..)
  have i := pure_move d (jumpBy u) u.2 β rc
  have j := pure_move d (jumpBy u) u.2 β (rc.mul a.cont)
  have g := a.pay R rc (fun _ => pp _) (inverse_out u P sz stable po)
  simp only [weigh,density0,Pi.one_apply,mul_one,mul_assoc] at g ⊢
  simp only [Pi.mul_apply] at j
  rw [← i,← j] at g
  simpa only [R,actor_back] using g
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Mosaic -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {d : Axis} {f : Chart.Probe} {C : ℝ} {S : Edge N → Prop}

lemma separated (sz : (N d).val = 16*m) (h : block 7 d f)
    (u v : Fin m × Bool) (e : v ≠ u) :
    Outside (bandAt d u) (fun U : Field N => sqRead N f (actor d (jumpBy v) v.2 U)) := by
  intro U V g
  apply congrArg (fun x : ℝ => x ^ 2)
  apply h
  intro x i a b
  let z : Edge N := ((fun j => (x j : ZMod (N j).val)),i)
  have c : (z.1 d).val = x d := by
    have t := v.1.isLt
    simp only [z,ZMod.val_natCast,Nat.mod_eq_of_lt (show x d < (N d).val by omega)]
  have t : sourceBand d z := by
    unfold sourceBand
    rw [c]
    exact ⟨a,b⟩
  have l := band_forward sz t v
  have w := g (forward d v z) (fun z => e (seat_inj (l.symm.trans z)))
  unfold forward at w
  unfold z at w
  simp only [input,actor,w]

/-- Translate and reflect the same conditional estimate into disjoint strips, then integrate them successively. -/
lemma expand_cond (c : 0 ≤ C) (sz : (N d).val = 16*m) (h : block 7 d f)
    (stable : ∀ (u : Fin m × Bool) z, S z → S (forward d u z))
    (a : Cond β (fun z => S z ∧ sourceBand d z) (sqRead N f) C) :
    Cond β S (sqRead N (expand 7 d m f)) (C^(2*m)) := by
  have g := cond_prod c (bandAt d)
    (fun (u : Fin m × Bool) U => sqRead N f (actor d (jumpBy u) u.2 U))
    (fun u => carry u sz (stable u) a) (separated sz h) univ
  rw [show sqRead N (expand 7 d m f) = _ from funext (sqRead_expand (m:=m) h (N:=N))]
  simpa only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm m] using g
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Board -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def pillar (z : Edge N) := sourceBand 0 z ∧ sourceBand 1 z

lemma board {C : ℝ} {f : Chart.Probe} (c : 0 ≤ C) (x : (N 0).val = 16*m)
    (y : (N 1).val = 16*m) (b : block 7 0 f) (g : block 7 1 f)
    (a : Cond β pillar (sqRead N f) C) :
    let B := sqRead N (expand 7 0 m (expand 7 1 m f))
    Continuous B ∧ weigh (Torus.gauge β) B ≤ C^((2*m)*(2*m)) * mass N (Torus.gauge β) := by
  have s := expand_cond (S:=sourceBand 0) c y g (fun u z t => by
    simpa only [sourceBand,forward,addrD,if_neg (by decide : (0:Axis) ≠ 1)] using t) a
  have v := expand_cond (S:=fun _ => True) (pow_nonneg c (2*m)) x
    (b.next (by decide : (1:Axis) ≠ 0) m) (fun _ _ _ => trivial) (by simpa only [true_and] using s)
  refine ⟨v.cont,?_⟩
  have p := v.pay 1 continuous_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simpa only [weigh,Stencil.mass,density0,Pi.one_apply,mul_one,pow_mul] using p
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Schwarz -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
/-- Put the square of the entire probe under the pure gauge law. The paired determinant integral carries no insertion. -/
lemma from_pure {c : ℝ} {f : Chart.Probe} (b : 0 ≤ β) (k : ℤ) (p : 0 ≤ c)
    (h : Continuous (sqRead N f))
    (a : weigh (Torus.gauge β) (sqRead N f) ≤ c^2 * mass N (Torus.gauge β)) :
    readout β k N f ≤ c * Stencil.ratio N β k := by
  let F (U : Field N) := f.f (input U)
  have m (U : Field N) : 0 ≤ F U := f.pos _
  have g : Continuous F := h.sqrt.congr fun U => Real.sqrt_sq (m U)
  have i : Integrable (fun U => Torus.gauge β U * sqRead N f U) (prior N) := int_real ((gauge_continuous β).mul h)
  have j := paired_integrable (N:=N) β k
  have l : Integrable (fun U => ‖density β k U‖ * F U) (prior N) := int_real ((density_continuous β k).norm.mul g)
  have e : (∫ U, ‖density β k U‖ * F U ∂prior N)^2 ≤
      weigh (Torus.gauge β) (sqRead N f) * mass N (Torus.paired β k) := by
    unfold weigh Stencil.mass
    refine Torus.quadratic (integral_nonneg fun U => mul_nonneg (gauge_pos _ U).le (sq_nonneg _))
      (integral_nonneg fun U => mul_nonneg (norm_nonneg _) (m U)) ?_
    intro r
    rw [← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) j]
    refine integral_mono (l.const_mul _) ((i.const_mul _).add j) fun U => ?_
    change _ ≤ r ^ 2 * (Torus.gauge β U * F U ^ 2) + Torus.paired β k U
    simp only [density,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gauge_pos β U).le,Torus.paired]
    linarith only [mul_nonneg (gauge_pos β U).le (sq_nonneg (r*F U - ‖determinant k U‖))]
  obtain ⟨u,v⟩ := both_positive b k N
  rw [readout,expectation,norm_div,Stencil.ratio,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (f.pos _)]
  refine le_of_sq_le_sq ?_ (mul_nonneg p (Real.sqrt_nonneg _))
  rw [mul_pow,Stencil.majorant,Real.sq_sqrt (mul_pos u v).le,← mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_right a v.le)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Transfer -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def testBox (N : Shape) (m : ℕ) := dim (N 2).val (span 7 m) (span 7 m)
lemma board_axes (N : Shape) (p : 0 < m) :
    (testBox N m 0).val = 16*m ∧ (testBox N m 1).val = 16*m ∧
    (testBox N m 2).val = (N 2).val := by
  have a : (Chart.length (span 7 m)).val = 16*m := by
    change max 1 (2*m*(7+1)) = 16*m
    omega
  exact ⟨a,a,height _ _ (N 2).pos⟩

lemma phase_exp (o : Mesh 1) {R : ℝ} (a : Shell.MarkFlow.logPrice o k ≤ R * beta 1 o.a) :
    Stencil.ratio o.sides (beta 1 o.a) k ≤ Real.exp (0 + R*1*beta 1 o.a) := by
  rw [zero_add,mul_one,← Real.log_le_iff_le_exp
    (zero_lt_one.trans_le (ratio_one_le (beta_pos o).le k o.sides))]
  exact a

lemma replicate {f : Chart.Probe} {c : ℝ}
    (p : 0 < c) (b : 0 ≤ β) (k : ℤ) (t : 0 < m)
    (x : block 7 0 f) (y : block 7 1 f) (sz : ∀ i, span 7 m ≤ (N i).val)
    (a : Cond β pillar (sqRead (testBox N m) f) (c^2)) :
    (readout β k N f / c) ^ ((2*m)*(2*m)) ≤
    Stencil.ratio (testBox N m) β k *
      Real.exp (penalty β k (N 0).val (span 7 m) (N 2).val (span 7 m) +
        ((2*m:ℕ):ℝ) * penalty β k (N 1).val (span 7 m) (N 0).val (N 2).val) := by
  obtain ⟨l,r,_⟩ := board_axes N t
  obtain ⟨j,g⟩ := board (sq_nonneg c) l r x y a
  rw [← pow_mul,Nat.mul_comm 2 ((2*m)*(2*m)),pow_mul] at g
  have h := from_pure b k (pow_nonneg p.le _) j g
  have u := duplicate b k t x y (sz 2) (sz 0) (sz 1)
  rw [identity_dim] at u
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm _ (c^_),← mul_assoc (c^_)]
  exact u.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Toll -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def Toll (β : ℝ) (k : ℤ) (N : Shape) (m : ℕ) (X : ℝ) :=
  ∀ f : Chart.Probe, block 7 0 f → block 7 1 f → ∀ c : ℝ, 0 < c →
    Cond β pillar (sqRead (testBox N m) f) (c^2) → readout β k N f ≤ X*c

/-- Charge the signed normalization and shortening penalties once across the full replicated rectangle. -/
theorem spatial_price {δ : ℝ} (k : ℤ) (h : L ∈ sizes) (p : 0 < δ)
    (d : ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ t : Axis,
      Chart.span 7 (blocks δ o) ≤ (o.sides t).val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      Toll (beta 1 o.a) k o.sides (blocks δ o) (1 + C*o.a) := by
  let S := physicalArm h 2
  let U := commonArm 7 L p
  obtain ⟨u,x⟩ := arm_limit (physicalArm h 0) U S U (spacing L) k
  obtain ⟨v,y⟩ := arm_limit (physicalArm h 1) U (physicalArm h 0) S (spacing L) k
  have g := rect_limit S U U (spacing L)
  obtain ⟨R,_,m⟩ := log_cost k (rect_pos S U U)
  let A : ℝ := 0
  have V : Tendsto (fun _ : Mesh 1 => (1:ℝ)) (approach thermalNode L) (𝓝 1) := tendsto_const_nhds
  have j : Tendsto (fun o : Mesh 1 => o.a * ((2*blocks δ o:ℕ):ℝ)) (approach thermalNode L)
      (𝓝 (2*δ)) := by
    refine ((block_length (r:=id) (spacing L) p).const_mul 2).congr fun o => ?_
    simp only [id_eq,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have t := spacing L
  have r := ((((t.mul_const A).add ((V.const_mul R).mul_const 4)).add
    (t.mul x)).add (j.mul y)).div (j.pow 2) (by positivity)
  let Z := (0*A + R*1*4 + 0*u + 2*δ*v) / (2*δ)^2
  let C := |Z|+1
  have q : Z < C := by unfold C; linarith [le_abs_self Z]
  have c : 0 ≤ C := by unfold C; positivity
  have w := t.const_mul C
  rw [mul_zero] at w
  refine ⟨Real.exp 1*C,mul_nonneg (Real.exp_pos _).le c,?_⟩
  filter_upwards [d,g.eventually m,r.eventually (gt_mem_nhds q),w.eventually (gt_mem_nhds zero_lt_one)]
    with o e a b l₀ f f₀ f₁ z zp h₀
  have s := replicate zp (beta_pos o).le k (blocks_pos δ o) f₀ f₁ e h₀
  exact (div_le_iff₀ zp).mp ((root_exp o.pos (blocks_pos δ o) s
    (phase_exp (rectangle S U U o) a) b.le).trans (grow c o.pos.le l₀.le))
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Clearance -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
lemma post_stamp (N : Shape) (u : Fin n) {l : ℕ} (t : Tile)
    (h : 16*n ≤ (N 2).val) (e : l ≤ 7) :
    ((Shell.offset (post N u l) (centerOffset t)) 2).val =
      16*u.val+l+(t 2).val := by
  have q : 16*u.val+l+(t 2).val < (N 2).val := by have := (t 2).isLt;omega
  have a : (Shell.offset (post N u l) (centerOffset t)) 2 =
      ((16*u.val+l+(t 2).val:ℕ) : ZMod (N 2).val) := by
    simp [Shell.offset,post,clockStep,pivot,centerOffset]
    ring
  rw [a,ZMod.val_natCast,Nat.mod_eq_of_lt q]

lemma outside_tile (w : Wide N) (x y : Site N)
    (p : ∀ t : Tile, Shell.offset y (centerOffset t) ≠ x) (i : Axis) : Clear x i y := by
  intro g U j z
  let f := fun _ : Fin 1 => y
  have b (W : Field N) : blades W y j z = blades (model 0 (extractLinks f W)) 0 j z := by
    have r := align_leaf (tile_single w y) (extractLinks f W) W 0 (j+1) (j+2) z.1 z.2
    rw [paste_extract] at r
    exact r
  have v : extractLinks f (hit (x,i) g U) = extractLinks f U := by
    funext u
    apply hit_off
    exact fun a => p u.1.2 (congrArg Prod.fst a)
  rw [b,b U,v]

lemma spaced (w : Wide N) (i : Axis) (h : 16*n ≤ (N 2).val) :
    SpacedPosts (fun u : Fin n => post N u 7) (fun u : Fin n => post N u 0) i := by
  have v (u j : Fin n) {l a : ℕ} (e : l ≤ 7) (b : a ≤ 7)
      (p : ∀ t : Tile, 16*j.val+a+(t 2).val ≠ 16*u.val+l+3) :
      Clear (post N u l) i (post N j a) := by
    apply outside_tile w
    intro t z
    have k := post_stamp N j t h b
    rw [z] at k
    have m := post_stamp N u (fun _ => 3) h e
    simp [Shell.offset,centerOffset] at m
    exact p t (k.symm.trans m)
  constructor
  · intro u j ne
    exact v u j le_rfl le_rfl (fun t => by have := (t 2).isLt; omega)
  · intro u j ne
    exact v u j (by decide) (by decide) (fun t => by have := (t 2).isLt; omega)
  intro u j
  exact v u j le_rfl (by decide) (fun t => by have := (t 2).isLt; omega)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Probes -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def envelope (t T : ℝ) (n : ℕ) := 1 + |t| * ((n:ℝ)*T)^2

lemma envelope_pos (t T : ℝ) (n : ℕ) : 0 < envelope t T n := by unfold envelope; positivity
end YMCS.Marked.XJ.Match.Ward
end
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma part_small (j : Bool) (s : ℝ) : part j s ≤ 1+|s| := by
  cases j <;> simp only [part,Bool.false_eq_true,if_false,if_true,max_le_iff] <;>
    constructor <;> linarith [le_abs_self s,neg_le_abs s]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Balance -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {C D E Z δ t : ℝ}

lemma balance (m : 0 < n) (u : 0 < a) (v : a ≤ 1) (p : 0 < δ)
    (l : δ ≤ (n:ℝ)*a) (b : 0 < T) (c : 0 ≤ C)
    (r : t = Real.sqrt a / ((n:ℝ)*T^2))
    (x : 1 - t*Z ≤ (1+C*a)*(1+5*a)) (y : Z ≤ (n:ℝ)^2 * (-D + E)) :
    D ≤ E + (5+6*C)/δ * (a*Real.sqrt a)*T^2 := by
  have s : 0 < Real.sqrt a := Real.sqrt_pos.mpr u
  have z : 0 < t := by rw [r]; positivity
  have g : t*((n:ℝ)^2 * (D-E)) ≤ (5+6*C)*a := by
    linarith only [x,mul_le_mul_of_nonneg_left y z.le,
      mul_le_mul_of_nonneg_left v (mul_nonneg c u.le)]
  rw [r] at g
  have f : (n:ℝ)*(D-E) ≤ (5+6*C)*Real.sqrt a*T^2 := by
    rw [← mul_le_mul_iff_right₀ s]
    field_simp at g
    linarith only [g,congrArg (fun x : ℝ => (5+6*C)*x*T^2) (Real.sq_sqrt u.le)]
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ p]
  by_cases k : 0 ≤ D-E
  · linarith only [mul_le_mul_of_nonneg_left l k,mul_le_mul_of_nonneg_right f u.le]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge k) p.le).trans (by positivity)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Power -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {s B δ C : ℝ}
def capLevel (a s : ℝ) := a ^ ((s - 3/2) / 2)

lemma balance_power (u : 0 < a) (v : a ≤ 1) (h : s ≤ (3/2-s)*(d:ℝ)) :
    2 * (B / capLevel a s ^ (2*d)) + C * (a*Real.sqrt a)*capLevel a s ^ 2 ≤
    (2*|B|+C)*a^s := by
  have f : a * Real.sqrt a * capLevel a s ^ 2 = a^s := by
    rw [capLevel,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast u.le]
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add u,← Real.rpow_add u]
    push_cast
    ring_nf
  rw [mul_assoc C,f,add_mul]
  apply add_le_add_left
  rw [capLevel,div_eq_mul_inv,← Real.rpow_mul_natCast u.le,← Real.rpow_neg u.le,
    ← mul_assoc]
  apply mul_le_mul (by linarith [le_abs_self B]) _ (by positivity) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge u v (by push_cast;linarith only [h])

lemma order_exists (h : s < 3/2) : ∃ d : ℕ, 0 < d ∧ s ≤ (3/2-s)*(d:ℝ) := by
  obtain ⟨d,e⟩ := exists_nat_gt (s/(3/2-s))
  refine ⟨d+1,by omega,?_⟩
  have a := (div_lt_iff₀ (sub_pos.mpr h)).mp e
  push_cast
  linarith
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Margins -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma test_wide (w : Wide N) (m : 0 < n) : Wide (testBox N n) := by
  obtain ⟨l,r,t⟩ := board_axes N m
  intro i
  fin_cases i
  · change 7 ≤ (testBox N n 0).val
    rw [l];omega
  · change 7 ≤ (testBox N n 1).val
    rw [r];omega
  change 7 ≤ (testBox N n 2).val
  rw [t]; exact w _
end YMCS.Marked.XJ.Match.Ward
end
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma thin_toll {ρ : ℝ} (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      Toll (beta 1 w.a) k w.sides (blocks δ w) (1+C*w.a) ∧
        16*blocks δ w ≤ (w.sides 2).val ∧
        8*(blocks δ w:ℝ)*w.a ≤ ρ := by
  obtain ⟨δ,g,m⟩ := fits_arm h 7
  let x := min δ (ρ/16)
  have a : 0 < x := lt_min g (by positivity)
  have b : ∀ᶠ w : Mesh 1 in approach thermalNode L, ∀ t : Axis,
      Chart.span 7 (blocks x w) ≤ (w.sides t).val := by
    filter_upwards [m] with w z t
    apply le_trans _ (z t)
    exact span_mono 7 (Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_right (min_le_left ..) w.pos.le)) _)
  obtain ⟨T,t,u⟩ := spatial_price k h a b
  refine ⟨x,T,a,t,?_⟩
  have l := (block_length (r:=id) (spacing L) a).const_mul 8
  have e : 8*x < ρ := by linarith [show x ≤ ρ/16 from min_le_right ..]
  filter_upwards [u,b,l.eventually (gt_mem_nhds e)] with w y f z
  refine ⟨y,?_,?_⟩
  · have e₂ := f 2
    unfold Chart.span at e₂
    omega
  change 8*(w.a*(blocks x w:ℝ)) < ρ at z
  linarith
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Patch -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

/-- Sum of the twelve plaquette losses based at a site. A single-link hit changes this sum by exactly the global action change. -/
def localLoss (x : Site N) (U : Field N) :=
  ∑ j : Axis, ∑ z : Corners, loss (blades U x j z)

lemma loss_le (U : Field N) (x : Site N) (j : Axis) (z : Corners) :
    loss (blades U x j z) ≤ localLoss x U :=
  (single_le_sum (f:=fun t => loss (blades U x j t)) (fun _ _ => (loss_range _).1)
    (mem_univ z)).trans (single_le_sum (f:=fun a => ∑ t, loss (blades U x a t))
      (fun _ _ => sum_nonneg fun _ _ => (loss_range _).1) (mem_univ j))

lemma loss_nn (x : Site N) (U : Field N) : 0 ≤ localLoss x U :=
  (loss_range _).1.trans (loss_le U x 0 (false,false))

lemma loss_cap {r : ℝ} (h : ∀ j z, loss (blades U x j z) ≤ r) :
    localLoss x U ≤ 12*r := by
  refine (sum_le_sum fun j _ => sum_le_sum fun z _ => h j z).trans_eq ?_
  norm_num [Corners,Axis]
  ring

lemma loss_ct (x : Site N) : Continuous (localLoss x) := by
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun z _ =>
    continuous_const.sub (continuous_half.comp (blade_cont x j z))

lemma loss_split (i : Axis) (x : Site N) (U : Field N) :
    localLoss x U = (∑ z, loss (fan U x i z)) +
      (∑ z, loss (blades U x i z)) + ∑ t : Bool,
        (loss (blades U x (i+1) (t,true)) + loss (blades U x (i+2) (true,t))) := by
  have g (f : Axis → ℝ) : ∑ j, f j = f i + f (i+1) + f (i+2) := by
    calc
      _ = ∑ j, f (i+j) := (Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fin.sum_univ_three,add_zero]
  rw [localLoss,g]
  simp [Corners,Fintype.sum_prod_type,fan_next,fan_prev,Half.orient,reverse_loss]
  ring

lemma outside_energy (w : Regular N) (x : Site N) (i : Axis) (g : SU) (U : Field N) :
    energy (hit (x,i) g U) - localLoss x (hit (x,i) g U) = energy U - localLoss x U := by
  have h (z) : fan (hit (x,i) g U) x i z = g * fan U x i z :=
    moved_loop w (cross_ne i z.1) _ _ _ _
  rw [loss_split i,loss_split i x U,eq_add_of_sub_eq (total_change w x i g U),sum_sub_distrib]
  simp only [fixed_next w,fixed_prev w,hit_blade,h]
  ring
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Contact -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

def Off (x : Site N) (i : Axis) (P : Field N → ℝ) :=
  ∀ g U, P (hit (x,i) g U) = P U
def responseR (β : ℝ) (x : Site N) (i : Axis) (s : Side) (U : Field N) :=
  β * contract x i (perpendicular i s) U - 3 * flux x i s U

/-- Zero-level Ward cancellation for the force including the derivative of its contracting clover. -/
lemma off_center (w : Regular N) (b : 0 < β) (x : Site N) (i : Axis) (s : Side)
    (c : Continuous P) (o : Off x i P) :
    weigh (density0 β P) (responseR β x i s) = 0 := by
  let F (U : Field N) : ℂ := P U
  have f : Continuous F := Complex.continuous_ofReal.comp c
  have t := all_axes (x:=x) (i:=i) w β 0 f (fun g U => congrArg Complex.ofReal (o g U)) s
  have z : coupledSource β 0 x i s 1 1 F =
      fun _ => coupledSource β 0 x i s 1 1 F 0 := by
    funext u
    simp [coupledSource,perColor,polarizedSource,determinant]
  rw [z] at t
  have l := t.unique (hasDerivAt_const _ _)
  rw [expectation,div_eq_zero_iff] at l
  have y := l.resolve_right (norm_pos_iff.mp (zpos b.le 0 N))
  apply Complex.ofReal_injective
  simp [weigh,density0,responseR,← integral_complex_ofReal,Complex.ofReal_mul,mul_assoc]
  simpa [density,determinant,F,mul_assoc] using y
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Shifted -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

def Vanish (β : ℝ) (x : Site N) (i : Axis) (Q : Field N → ℝ) :=
  ∀ P, Continuous P → Off x i P → weigh (density0 β P) Q = 0

lemma tilt (w : Regular N) (μ : ℝ) (e : Vanish (β+μ) x i Q) :
    Vanish β x i (fun U => Real.exp (-(μ*localLoss x U)) * Q U) := by
  intro P c f
  let R (U : Field N) := P U * Real.exp (μ*(energy U - localLoss x U))
  have r : Continuous R := c.mul (Real.continuous_exp.comp
    (continuous_const.mul (energy_continuous.sub (loss_ct x))))
  have u : Off x i R := fun g U => by simp only [R,f g U,outside_energy w]
  refine Eq.trans ?_ (e R r u)
  apply integral_congr_ae
  filter_upwards with U
  have v : Torus.gauge β U * Real.exp (-(μ*localLoss x U)) =
      Torus.gauge (β+μ) U * Real.exp (μ*(energy U - localLoss x U)) := by
    rw [Torus.gauge,Torus.gauge,← Real.exp_add,← Real.exp_add]
    congr 1;ring
  dsimp only [density0,R]
  linear_combination P U * Q U * v

def dampLoss (μ : ℝ) (x : Site N) (U : Field N) := Real.exp (-(μ*localLoss x U))
/-- Remainder after d+1 local coupling differences with step μ. The last summand accounts for the change of the Ward coefficient. -/
def rest (β μ : ℝ) (d : ℕ) (x : Site N) (i : Axis) (s : Side) (U : Field N) :=
  (1-dampLoss μ x U)^d *
    ((1-dampLoss μ x U)*responseR β x i s U -
      (d+1:ℝ)*μ*dampLoss μ x U*contract x i (perpendicular i s) U)

lemma Vanish.diff (v : Vanish β x i P) (z : Vanish β x i Q)
    (c : Continuous P) (t : Continuous Q) : Vanish β x i (fun U => P U-Q U) := by
  intro R r a
  have f : Continuous (density0 β R) := density_cont r β
  have y := v R r a
  have u := z R r a
  unfold weigh at *
  simp only [mul_sub,integral_sub (int_real (show Continuous (fun U => density0 β R U*P U)
    from f.mul c)) (int_real (show Continuous (fun U => density0 β R U*Q U) from f.mul t)),y,u,sub_zero]

lemma resp_ct (β : ℝ) (x : Site N) (i : Axis) (s : Side) :
    Continuous (responseR β x i s) :=
  (continuous_const.mul (contract_cont ..)).sub (continuous_const.mul (flux_cont ..))

lemma exp_ct (μ : ℝ) (x : Site N) : Continuous (dampLoss μ x) :=
  Real.continuous_exp.comp ((continuous_const.mul (loss_ct x)).neg)

lemma rest_ct (β μ : ℝ) (d : ℕ) (x : Site N) (i : Axis) (s : Side) :
    Continuous (rest β μ d x i s) := by
  have := exp_ct μ x
  have := resp_ct β x i s
  have z := contract_cont x i (perpendicular i s)
  unfold rest;fun_prop
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Difference -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

/-- Take a finite difference of two exactly centered insertions. The tilt moves the change of coupling inside the local patch. -/
lemma rest_zero (w : Regular N) (b : 0 < β) (h : 0 ≤ μ)
    (d : ℕ) (x : Site N) (i : Axis) (s : Side) : Vanish β x i (rest β μ d x i s) := by
  have v {r : ℝ} (y : 0 < r) : Vanish r x i (responseR r x i s) :=
    fun _ c o => off_center w y x i s c o
  induction d generalizing β with
  | zero =>
    have e : rest β μ 0 x i s = fun U =>
        responseR β x i s U - dampLoss μ x U * responseR (β+μ) x i s U := by
      funext U;unfold rest responseR;push_cast;ring
    rw [e]
    exact (v b).diff (tilt w μ (v (by positivity))) (resp_ct ..) ((exp_ct ..).mul (resp_ct ..))
  | succ d ih =>
    have e : rest β μ (d+1) x i s = fun U =>
        rest β μ d x i s U - dampLoss μ x U * rest (β+μ) μ d x i s U := by
      funext U;unfold rest responseR;push_cast;rw [pow_succ];ring
    rw [e]
    exact (ih b).diff (tilt w μ (ih (by positivity))) (rest_ct ..) ((exp_ct ..).mul (rest_ct ..))
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Envelope -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

def factorD (d : ℕ) : ℝ := 600*((d:ℝ)+1)
lemma factor_pos (d : ℕ) : 0 < factorD d := by unfold factorD;positivity

lemma expense (b : 1 ≤ β) (x : Site N) (i : Axis) (s : Side) (U : Field N) :
    |contract x i (perpendicular i s) U| ≤ 144*localLoss x U ∧
    |responseR β x i s U| ≤ 150*(β*localLoss x U) := by
  have h := force_cost i s (loss_le U x) (by norm_num : |(1:ℝ)| ≤ 2) (by norm_num : |(1:ℝ)| ≤ 2)
  rw [force_full] at h
  refine ⟨h, (abs_sub _ _).trans ?_⟩
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by linarith : 0 < β)]
  linarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ β),flux_size i s (loss_le U x),
    mul_le_mul_of_nonneg_right b (loss_nn x U),loss_nn x U]

lemma exp_basic {z : ℝ} (p : 0 ≤ z) : 0 ≤ Real.exp (-z) ∧ Real.exp (-z) ≤ 1 ∧
    1 - Real.exp (-z) ≤ z ∧ Real.exp (-z) * z ≤ 1 := by
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith),
    by linarith [Real.add_one_le_exp (-z)],?_⟩
  rw [Real.exp_neg,inv_mul_eq_div,div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp z]

lemma power_diff {e : ℝ} (l : 0 ≤ e) (h : e ≤ 1) (d : ℕ) :
    0 ≤ (1-e)^d ∧ (1-e)^d ≤ 1 ∧ 1-(1-e)^d ≤ d*e := by
  have a := sub_nonneg.mpr h
  have p (n : ℕ) : (1-e)^n ≤ 1 := pow_le_one₀ a (by linarith)
  refine ⟨pow_nonneg a _,p d,?_⟩
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ];push_cast;linarith [mul_le_mul_of_nonneg_right (p d) l]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Scalar -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {L₀ F₀ R₀ u e : ℝ}

lemma cap_aux (l : 0 ≤ L₀) (g : |F₀| ≤ 144 * L₀) (r : |R₀| ≤ 150 * (β * L₀))
    (b : 1 ≤ β) (t : 1 ≤ T) (d : ℕ)
    (y : u = β / T * L₀) (a : e = Real.exp (-u)) :
    let M := (1-e)*R₀ - (d+1:ℝ)*(β/T)*e*F₀
    |M| ≤ factorD d * (β*L₀) ∧
    |R₀-(1-e)^d*M| ≤ factorD d * (β*L₀) ∧
    |R₀-(1-e)^d*M| ≤ factorD d * T := by
  have b₀ : 0 < β := by linarith
  have t₀ : 0 < T := by linarith
  have u₀ : 0 ≤ u := by rw [y];positivity
  obtain ⟨o,h,_,z⟩ := exp_basic u₀
  subst e
  obtain ⟨v,w,_⟩ := power_diff o h d
  obtain ⟨v',w',j⟩ := power_diff o h (d+1)
  have p : u ≤ β*L₀ := by
    rw [y]
    exact mul_le_mul_of_nonneg_right (div_le_self b₀.le t) l
  have m : 0 ≤ β*L₀ := by positivity
  have e₀ := mul_le_of_le_one_left u₀ h
  have c : |(d+1:ℝ)*(β/T)*Real.exp (-u)*F₀| ≤
      144*(d+1:ℝ)*(Real.exp (-u)*u) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d+1:ℝ)*(β/T)*Real.exp (-u))]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by rw [y];ring)
  intro M
  have a : |M| ≤ 150*(β*L₀)+144*(d+1:ℝ)*(β*L₀) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans r)
      (c.trans (mul_le_mul_of_nonneg_left (e₀.trans p) (by positivity)))
  have y₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) m
  refine ⟨by unfold factorD;linarith only [a,m,y₀],?_,?_⟩
  · have q := abs_sub R₀ ((1-Real.exp (-u))^d*M)
    rw [abs_mul,abs_of_nonneg v] at q
    unfold factorD
    linarith only [q,a,m,y₀,r,mul_le_of_le_one_left (abs_nonneg M) w]
  rw [show R₀ - (1-Real.exp (-u))^d*M =
      (1-(1-Real.exp (-u))^(d+1))*R₀ + (1-Real.exp (-u))^d*
      ((d+1:ℝ)*(β/T)*Real.exp (-u)*F₀) by unfold M;rw [pow_succ];ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr w'),abs_of_nonneg v]
  push_cast at j
  have x := mul_le_mul j r (abs_nonneg _) (by positivity)
  have q : Real.exp (-u) * (β*L₀) ≤ T := by
    have z' := mul_le_mul_of_nonneg_right z t₀.le
    rwa [one_mul,show Real.exp (-u)*u*T = Real.exp (-u)*(β*L₀) by rw [y];field_simp] at z'
  have a₀ := mul_le_of_le_one_left (abs_nonneg ((d+1:ℝ)*(β/T)*Real.exp (-u)*F₀)) w
  unfold factorD
  linarith only [x,a₀,c,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (d+1:ℝ)),
    mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (d+1:ℝ)),t,
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Regulator -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

structure Spec where
  order : ℕ
  side : Side

def term (β T : ℝ) (q : Spec) (x : Site N) (i : Axis) (U : Field N) :=
  (1-dampLoss (β/T) x U) * responseR β x i q.side U -
  (q.order+1:ℝ)*(β/T)*dampLoss (β/T) x U*contract x i (perpendicular i q.side) U

def limitedR (β T : ℝ) (q : Spec) (x : Site N) (i : Axis) (U : Field N) :=
  (responseR β x i q.side U - rest β (β/T) q.order x i q.side U)/factorD q.order

lemma caps (b : 1 ≤ β) (t : 1 ≤ T) (q : Spec) (x : Site N) (i : Axis) (U : Field N) :
    |term β T q x i U / factorD q.order| ≤ β * localLoss x U ∧
    |limitedR β T q x i U| ≤ β * localLoss x U ∧ |limitedR β T q x i U| ≤ T := by
  obtain ⟨g,r⟩ := expense b x i q.side U
  obtain ⟨a,y,z⟩ := cap_aux (loss_nn x U) g r b t q.order rfl rfl
  have h := factor_pos q.order
  simp only [limitedR,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact ⟨a.trans_eq (mul_comm ..),y.trans_eq (mul_comm ..),z.trans_eq (mul_comm ..)⟩

lemma lim_zero (w : Regular N) (b : 0 < β) (t : 0 < T) (q : Spec) (x : Site N) (i : Axis) :
    Vanish β x i (limitedR β T q x i) := by
  have z : Vanish β x i (responseR β x i q.side) := fun _ c f => off_center w b x i q.side c f
  have v := z.diff (rest_zero w b (div_pos b t).le q.order x i q.side) (resp_ct ..) (rest_ct ..)
  intro P c f
  have a := v P c f
  simp only [weigh,limitedR,← mul_div_assoc,integral_div]
  rw [weigh] at a
  rw [a,zero_div]

lemma lim_ct (β T : ℝ) (q : Spec) (x : Site N) (i : Axis) :
    Continuous (limitedR β T q x i) := ((resp_ct ..).sub (rest_ct ..)).div_const _
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Forms -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Forest (hit hit_off)
open Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (continuous_half)
variable {s : Side} {μ : ℝ}

lemma dep_axes {y : Site M} {V : Field M} (h : ∀ j z, blades U x j z = blades V y j z)
    (i : Axis) (s : Side) :
    localLoss x U = localLoss y V ∧ contract x i (perpendicular i s) U =
      contract y i (perpendicular i s) V ∧ flux x i s U = flux y i s V := by
  have v (b : ℝ) := LeafTest.response_dep b i s x y U V h
  simp only [LeafTest.response,Complex.ofReal_inj] at v
  exact ⟨by simp only [localLoss,h],by linarith only [v 0,v 1],by linarith only [v 0]⟩

lemma dep_limit {y : Site M} {V : Field M} (h : ∀ j z, blades U x j z = blades V y j z)
    (β T : ℝ) (q : Spec) (i : Axis) : limitedR β T q x i U = limitedR β T q y i V := by
  obtain ⟨a,b,c⟩ := dep_axes h i q.side
  simp only [limitedR,rest,responseR,dampLoss,a,b,c]

namespace Full

def Valid (β T : ℝ) (d : Spec) := 1 ≤ β ∧ 1 ≤ T ∧ 0 < d.order

lemma safe_bound (i : Axis) (β : ℝ) (_b : 0 < T) {d : Spec}
    (l : Valid β T d) (x : Site N) (U : Field N) :
    |limitedR β T d x i U| ≤ T := (caps l.1 l.2.1 d x i U).2.2

lemma safe_fixed (a : Clear x i y) (β T : ℝ) (d : Spec) (j : Axis) :
    Off x i (limitedR β T d y j) := fun g U => dep_limit (a g U) β T d j

lemma wt_cross (w : Regular N) (b : 0 < β) (t : 0 < T) (d : Spec)
    (c : Continuous P) (f : Off x i P) (e : Continuous Q) (g : Off x i Q) :
    weigh (density0 β P) (fun U => Q U * limitedR β T d x i U) = 0 := by
  have z := lim_zero w b t d x i (P*Q) (c.mul e)
    (fun u U => by simp only [Pi.mul_apply,f u U,g u U])
  simpa only [weigh,density0,Pi.mul_apply,mul_assoc] using z

end Full
end YMCS.Marked.XJ.Match.Ward
end

/-! ## FullMoments -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
namespace Full
variable {d : Spec}
def line (β T : ℝ) (d : Spec) (i : Axis) {ι : Type} (x : ι → Site N) (s : Finset ι)
    (U : Field N) := ∑ j ∈ s, limitedR β T d (x j) i U

variable {ι : Type} {p : ι → Site N} {s : Finset ι}

lemma line_cont (_w : Regular N) (β T : ℝ) (d : Spec) (i : Axis) (p : ι → Site N) (s : Finset ι) :
    Continuous (line β T d i p s) :=
  continuous_finsetSum _ (fun _ _ => (lim_ct ..))

lemma line_fixed (e : ∀ j ∈ s, Clear x i (p j)) (β T : ℝ) (d : Spec) (j : Axis) :
    Off x i (line β T d j p s) :=
  fun t U => sum_congr rfl fun l q => Full.safe_fixed (e l q) β T d j t U

lemma increment (w : Regular N) (b : 0 < β) (t : 0 < T) (l : Valid β T d)
    (i : Axis) (v : Continuous P) (u : ∀ U, 0 ≤ P U) (f : Off x i P)
    (c : Continuous Q) (e : Off x i Q) :
    let A := density0 β P
    let Y := limitedR β T d x i
    weigh A (fun U => (Y U + Q U)^2) ≤ weigh A (fun U => Q U^2) + T^2 * weigh A 1 ∧
    weigh A (fun U => (Y U + Q U)^4) ≤ weigh A (fun U => Q U^4) +
      8*T^2 * weigh A (fun U => Q U^2) + 3*T^4 * weigh A 1 := by
  intro A Y
  have a : Continuous A := density_cont v β
  have y : Continuous Y := (lim_ct ..)
  have r (U) : |Y U| ≤ T := Full.safe_bound i β t l x U
  have m : ∀ U, 0 ≤ A U := real_density u β
  have q (k : ℕ) : Continuous (fun U => Q U^k) := c.pow _
  have h : weigh A (fun U => Q U * Y U) = 0 := Full.wt_cross w b t _ v f c e
  have h' : weigh A (fun U => Q U^3 * Y U) = 0 :=
    Full.wt_cross w b t _ v f (q 3) (fun r U => by simp only [e r U])
  constructor
  · apply le_trans (b:=weigh A (fun U => Q U^2 + 2*(Q U * Y U) + T^2))
    · refine weigh_le a m (by fun_prop) (by fun_prop) fun U => ?_
      have g := pow_le_pow_left₀ (abs_nonneg _) (r U) 2
      rw [sq_abs] at g
      linarith only [g]
    rw [weigh_add a (by fun_prop) continuous_const,
      weigh_add a (q 2) (by fun_prop),weigh_const,weigh_scale,h,mul_zero,add_zero]
  apply le_trans (b:=weigh A (fun U => Q U^4 + 4*(Q U^3*Y U) + 8*T^2*Q U^2 + 3*T^4))
  · exact weigh_le a m (by fun_prop) (by fun_prop) fun U => algebra4 (r U)
  rw [weigh_add a (by fun_prop) continuous_const,weigh_add a (by fun_prop) (by fun_prop),
    weigh_add a (q 4) (by fun_prop),weigh_const,weigh_scale,weigh_scale,h',mul_zero,add_zero]

/-- Bound the second and fourth moments by removing one marked link at a time. -/
theorem line_moments (w : Regular N) (b : 0 < β) (t : 0 < T) (l : Valid β T d)
    (i : Axis) (v : Continuous P) (u : ∀ U, 0 ≤ P U)
    (e : ∀ j k, j ≠ k → Clear (p j) i (p k))
    (f : ∀ j, Off (p j) i P) (s : Finset ι) :
    let A := density0 β P
    let X := line β T d i p s
    weigh A (fun U => X U^2) ≤ s.card*T^2 * weigh A 1 ∧
    weigh A (fun U => X U^4) ≤ 4*(s.card:ℝ)^2*T^4 * weigh A 1 := by
  let A := density0 β P
  have n : 0 ≤ weigh A 1 := wt_nonneg (real_density u β) (fun _ => zero_le_one)
  induction s using Finset.induction_on with
  | empty => simp [line,weigh]
  | @insert z s h ih =>
    have a := increment w b t l i v u (f z) (line_cont w β T d i p s)
      (line_fixed (fun y g => e z y (fun r => h (r.symm ▸ g))) β T d i)
    have r : line β T d i p (insert z s) =
        fun U => limitedR β T d (p z) i U + line β T d i p s U := by
      funext U
      simp only [line,sum_insert h]
    simp only [r,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    constructor
    · exact a.1.trans (by linarith only [ih.1])
    refine a.2.trans ?_
    have y := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 8*T^2 by positivity)
    dsimp only [A] at n
    linarith only [ih.2,y,mul_nonneg (pow_nonneg t.le 4) n]

variable {p q : Fin n → Site N}

lemma cross_zero (w : Regular N) (b : 0 < β) (t : 0 < T) (d : Spec) {p : Fin n → Site N}
    (v : Continuous P) (f : ∀ j, Off (p j) i P)
    (c : Continuous Q) (e : ∀ j, Off (p j) i Q) :
    weigh (density0 β P) (fun U => line β T d i p univ U * Q U) = 0 := by
  have a (j : Fin n) : Integrable (fun U => density0 β P U * (Q U * limitedR β T d (p j) i U))
      (prior N) := int_real ((density_cont v β).mul (c.mul (lim_ct ..)))
  unfold weigh line
  simp only [mul_sum,mul_comm _ (Q _)]
  rw [integral_finsetSum _ (fun j _ => a j)]
  exact sum_eq_zero fun j _ => Full.wt_cross w b t d v (f j) c (e j)

lemma both_moments (w : Regular N) (b : 0 < β) (t : 0 < T) (l : Valid β T d)
    (_j : i ≠ 2) (v : Continuous P) (u : ∀ U, 0 ≤ P U)
    (g : SpacedPosts p q i) (f : ∀ j, Off (p j) i P) (h : ∀ j, Off (q j) i P) :
    let A := density0 β P
    let Y := line β T d i q univ
    let X := line β T d i p univ
    let Z := fun U => X U * Y U
    weigh A Z = 0 ∧
    weigh A (fun U => Z U^2) ≤ ((n:ℝ)*T^2)^2 * weigh A 1 ∧
    weigh A (fun U => Z U^4) ≤ 16*((n:ℝ)*T^2)^4 * weigh A 1 := by
  intro A Y X Z
  have c : Continuous Y := line_cont w ..
  have e (a) : Off (p a) i Y := line_fixed (fun y _ => g.across a y) β T d i
  refine ⟨cross_zero w b t d v f c e,?_⟩
  have a := line_moments w b t l i v u g.right h univ
  have z (s : ℕ) (o : Even s) :=
    line_moments w b t l i (P:=fun U => P U * Y U ^ s) (v.mul (c.pow s))
      (fun U => mul_nonneg (u U) (o.pow_nonneg _)) g.left
      (fun a r U => by simp only [f a r U,e a r U]) univ
  have s := (z 2 (by decide)).1
  have r := (z 4 (by decide)).2
  simp only [product_weight,Pi.one_apply,one_mul,card_univ,Fintype.card_fin] at s r a
  constructor
  · dsimp only [Z]
    simp only [mul_pow]
    refine s.trans ((mul_le_mul_of_nonneg_left a.1 (show 0 ≤ (n:ℝ)*T^2 by positivity)).trans_eq ?_)
    dsimp only [A]
    ring
  dsimp only [Z]
  simp only [mul_pow]
  refine r.trans ((mul_le_mul_of_nonneg_left a.2 (show 0 ≤ 4*(n:ℝ)^2*T^4 by positivity)).trans_eq ?_)
  dsimp only [A]
  ring

end Full
end YMCS.Marked.XJ.Match.Ward
end

/-! ## FullWires -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
namespace Full
variable {d : Spec}
def samples (β T : ℝ) (d : Spec) (n : ℕ) (i : Axis) (l : ℕ) (U : Field N) :=
  line β T d i (fun u : Fin n => post N u l) univ U

def wires (N : Shape) (β T : ℝ) (d : Spec) (n : ℕ) (i : Axis) (l : ℕ) (U : Input) :=
  ∑ u : Fin n, limitedR β T d (pivot N) i (unpack (Unpaired.travel (jump u.val l) U))

lemma wired (w : Wide N) (v : Wide M) (i : Axis)
    (β T : ℝ) (d : Spec) (n l : ℕ) (U : Field M) :
    wires N β T d n i l (input U) = samples β T d n i l U := by
  apply sum_congr rfl
  intro u _
  have g : LocalPhase.node M (jump u.val l) = clockStep M (16*(u.val:ℤ)+l) := by
    rw [jump_site,clock_add]
    have e : Chart.span 7 u.val = 16*u.val := by unfold Chart.span;ring
    simp only [displacement,e,clockStep,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
      Int.cast_ofNat,Nat.cast_ofNat]
  rw [travel_input,g]
  apply dep_limit
  intro j z
  rw [same_blades w v]
  simp only [blades,leaf,path_slide,face_slide,addr_back]
  rfl

set_option maxHeartbeats 500000 in
lemma wires_block (w : Wide N) (i : Axis) (β T : ℝ) (d : Spec) (n l : ℕ)
    (a : Axis) (b : a ≠ 2) (U V : Input)
    (g : ∀ (y : Chart.Index) (j : Axis), y a ≤ 7 → (j = a → y a < 7) →
      U (y,j) = V (y,j)) :
    wires N β T d n i l U = wires N β T d n i l V := by
  apply sum_congr rfl
  intro u _
  apply dep_limit
  intro j z
  rw [tile_blade w,tile_blade w,inner_unpack w,inner_unpack w]
  have k : Unpaired.inner (Unpaired.travel (jump u.val l) U) =
      Unpaired.inner (Unpaired.travel (jump u.val l) V) := by
    funext c
    refine g (jump u.val l + fun r => (c.1.2 r).val) c.2 ?_ ?_ <;>
      simp only [Pi.add_apply,jump,Pi.single_eq_of_ne b,zero_add] <;>
      have := (c.1.2 a).isLt <;> omega
  rw [k]

end Full
end YMCS.Marked.XJ.Match.Ward
end

/-! ## FullCost -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
namespace Full
variable {d : Spec}
def mixed (β T : ℝ) (d : Spec) (n : ℕ) (i : Axis) (U : Field N) :=
  samples β T d n i 7 U * samples β T d n i 0 U

lemma mixed_cont (w : Wide N) (β T : ℝ) (d : Spec) (n : ℕ) (i : Axis) :
    Continuous (mixed (N:=N) β T d n i) :=
  (line_cont (wide_regular w) ..).mul (line_cont (wide_regular w) ..)

lemma wires_meas (_w : Wide N) (β T : ℝ) (d : Spec) (n l : ℕ) (i : Axis) :
    Measurable (wires N β T d n i l) := by
  apply Finset.measurable_sum
  intro u _
  exact (lim_ct ..).measurable.comp (unpack_meas.comp
    (show Measurable (Unpaired.travel (jump u.val l)) by unfold Unpaired.travel;fun_prop))

lemma wires_bound (N : Shape) (i : Axis) (b : 0 < T) (l : Valid β T d) (n s : ℕ)
    (U : Input) : |wires N β T d n i s U| ≤ n * T := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun _ _ => Full.safe_bound i β b l _ _)).trans_eq ?_)
  simp

def tester (w : Wide N) (_p : i ≠ 2) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n : ℕ) (t : ℝ) (j : Bool) : Chart.Probe where
  f U := part j (t*(wires N β T d n i 7 U * wires N β T d n i 0 U)) / envelope t T n
  meas := ((part_cont j).measurable.comp (measurable_const.mul
    ((wires_meas w ..).mul (wires_meas w ..)))).div_const _
  pos _ := div_nonneg (part_nonneg ..) (envelope_pos ..).le
  hi U := by
    rw [div_le_one (envelope_pos ..)]
    apply (part_small ..).trans
    rw [abs_mul,abs_mul,envelope,sq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul
      (wires_bound N i b l n 7 U) (wires_bound N i b l n 0 U)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)) _

lemma tester_block (w : Wide N) (p : i ≠ 2) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n : ℕ) (t : ℝ) (j : Bool) {a : Axis} (e : a ≠ 2) :
    block 7 a (tester w p β b l n t j) := by
  intro U V h
  simp only [tester,wires_block w i β T d n 7 a e U V h,wires_block w i β T d n 0 a e U V h]

lemma tester_eq (w : Wide N) (v : Wide M) (p : i ≠ 2) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n : ℕ) (t : ℝ) (j : Bool) (U : Field M) :
    (tester w p β b l n t j).f (input U) =
      part j (t * mixed β T d n i U) / envelope t T n := by
  simp only [tester,mixed,wired w v i]

open Torus.Vacuum.Forest (hit_off)
lemma outside_fixed (v : Wide N) (g : Outside pillar P) (u : Fin n) (l : ℕ) (i : Axis) :
    Off (post N u l) i P := by
  have a (j : Axis) (ne : j ≠ 2) : (post N u l j).val = 3 := by
    have m : 3 < (N j).val := lt_of_lt_of_le (by decide : 3 < 7) (v j)
    simp only [post,Pi.add_apply,clockStep,Pi.single_eq_of_ne ne,add_zero,pivot]
    change ((↑(3:ℕ) : ZMod (N j).val)).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt m]
  have h : pillar (post N u l,i) := by
    simp only [pillar,sourceBand,a 0 (by decide),a 1 (by decide)]
    omega
  intro t U
  apply g
  intro z f
  apply hit_off
  exact fun r => f (r.symm ▸ h)

lemma tester_cond (w : Wide N) (v : Wide M) (h : 16*n ≤ (M 2).val)
    (p : i ≠ 2) (b : 0 < β) (e : 0 < T) (l : Valid β T d)
    {t : ℝ} (r : a = (t*((n:ℝ)*T^2))^2) (j : Bool) :
    Cond β pillar (sqRead M (tester w p β e l n t j)) ((price j a / envelope t T n)^2) := by
  have f : Continuous (mixed (N:=M) β T d n i) := mixed_cont v ..
  have y : Continuous (fun U : Field M => (part j (t * mixed β T d n i U))^2) :=
    ((part_cont j).comp (continuous_const.mul f)).pow _
  unfold sqRead
  simp only [tester_eq w v p β e l n t j]
  refine ⟨?_,fun _ => sq_nonneg _,?_⟩
  · simp only [div_pow]
    exact y.div_const _
  intro P pc pp po
  obtain ⟨z,s,q⟩ := both_moments (wide_regular v) b e l p pc pp (spaced v i h)
    (fun u => outside_fixed v po u 7 i) (fun u => outside_fixed v po u 0 i)
  have u := parts_bound (Z:=mixed β T d n i) (density_cont pc β) (real_density pp β)
    f z s q r j
  simp only [weigh,div_pow,← mul_div_assoc,integral_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right u (sq_nonneg _)

variable {X t : ℝ}

lemma tester_transfer (w : Wide N) (v : Wide (testBox N n)) (h : 16*n ≤ (N 2).val)
    (p : i ≠ 2) (b : 0 < β) (e : 0 < T) (l : Valid β T d) (m : 0 < n)
    (r : a = (t*((n:ℝ)*T^2))^2) (g : 0 < a) (j : Bool)
    (u : Toll β k N n X) :
    ‖expectation β k (fun U : Field N => (part j (t*mixed β T d n i U) : ℂ))‖ ≤ X * price j a := by
  have z := envelope_pos t T n
  have q := u (tester w p β e l n t j)
    (tester_block w p β e l n t j (by decide)) (tester_block w p β e l n t j (by decide))
    _ (div_pos (price_pos j g) z) (tester_cond w v (by rw [(board_axes N m).2.2];exact h)
      p b e l r j)
  simp only [readout,tester_eq w w p β e l n t j,← inv_mul_eq_div,Complex.ofReal_mul,Complex.ofReal_inv] at q
  rw [expect_factor,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg z.le,
    inv_mul_eq_div,inv_mul_eq_div,← mul_div_assoc] at q
  exact (div_le_div_iff_of_pos_right z).mp q

/-- The positive and negative parts of 1−tZ together control the signed real part without assuming positivity. -/
lemma mixed_lower (w : Wide N) (v : Wide (testBox N n)) (h : 16*n ≤ (N 2).val)
    (p : i ≠ 2) (b : 0 < β) (e : 0 < T) (l : Valid β T d) (m : 0 < n)
    (r : a = (t*((n:ℝ)*T^2))^2) (g : 0 < a) (u : Toll β k N n X) :
    1 - t*(expectation β k (fun U : Field N => (mixed β T d n i U : ℂ))).re ≤ X*(1+5*a) := by
  let R (j : Bool) (U : Field N) : ℂ := part j (t*mixed β T d n i U)
  have c (j : Bool) : Continuous (R j) := Complex.continuous_ofReal.comp
    ((part_cont j).comp (continuous_const.mul (mixed_cont w ..)))
  have f (j : Bool) : ‖expectation β k (R j)‖ ≤ X * price j a :=
    tester_transfer w v h p b e l m r g j u
  have z := (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (f false) (f true)))
  rw [lin_sub β k (c false) (c true)] at z
  simp only [R,← Complex.ofReal_sub,part_diff] at z
  simp only [Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,price,if_true,Bool.false_eq_true,if_false] at z
  have y : Continuous (fun U : Field N => (t:ℂ)*(mixed β T d n i U : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (mixed_cont w ..))
  rw [← lin_sub β k (continuous_const (y:=(1:ℂ))) y,normalized b.le,expect_factor,
    Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re] at z
  linarith only [z]

end Full
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Rated -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Torus.Vacuum.Comparison
structure Rated (β : ℝ) (f : Site N → Field N → ℝ) : Prop where
  cont : ∀ x, Continuous (f x)
  dep : ∀ {x y : Site N} {U V : Field N}, (∀ j z, blades U x j z = blades V y j z) →
    f x U = f y V
  bound : ∀ x U, |f x U| ≤ β * localLoss x U

variable {f : Site N → Field N → ℝ}

lemma rated_heat (w : Wide N) (b : 0 < β) (t : Rated β f) :
    HeatFactor (fun U => (f (pivot N) U : ℂ) / (↑(24*β:ℝ):ℂ)) := by
  have g (U : Field N) : ‖(f (pivot N) U : ℂ) / (↑(24*β:ℝ):ℂ)‖ ≤ localLoss (pivot N) U / 24 := by
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg
      (by positivity : 0 ≤ 24*β),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [t.bound (pivot N) U]
  refine ⟨⟨((Complex.continuous_ofReal.comp (t.cont _)).div_const _).measurable,
    fun U => (g U).trans ?_,fun U V e => ?_⟩,fun U => (g U).trans ?_⟩
  · linarith only [loss_cap (U:=U) (x:=pivot N) (fun _ _ => (loss_range _).2)]
  · have h : Unpaired.inner (Chart.input U) = Unpaired.inner (Chart.input V) := by
      funext z
      refine e _ _ fun d => ?_
      change (((z.1.2 d).val : ZMod (N d).val)).val < 7
      rw [ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (z.1.2 d).isLt
    rw [t.dep (x:=pivot N) (y:=pivot N) (U:=U) (V:=V) ?_]
    intro j z
    rw [tile_blade w U,tile_blade w V,h]
  linarith only [loss_cap (blade_cost U),cost_pos 6 U]

def Hotter (β : ℝ) (d : ℕ) (F : Field N → ℂ) :=
  ∃ G : Field N → ℂ, Heated d G ∧ ∀ U, F U = (↑(24*β:ℝ):ℂ)^d * G U

lemma hot_add (w : Wide N) (b : 0 < β) (t : Rated β f) (x : Site N)
    (u : Hotter β d F) : Hotter β (d+1) (fun U => (f x U : ℂ) * F U) := by
  have v : addr (x-pivot N) (pivot N) = x := by
    change pivot N + (x-pivot N) = x
    abel
  have e (U : Field N) : f (pivot N) (slide (x-pivot N) U) = f x U := by
    apply t.dep
    intro j z
    simp only [blades,leaf,path_slide,face_slide,addr_back,v]
  obtain ⟨G,g,h⟩ := u
  refine ⟨_,g.insert x (rated_heat w b t),?_⟩
  intro U
  dsimp only
  rw [e,h,pow_succ]
  have z := Complex.ofReal_ne_zero.mpr (by positivity : (24*β:ℝ) ≠ 0)
  field_simp
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Pricing -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {f g h : Site N → Field N → ℝ} {B : ℝ}
def fee (d : ℕ) (B : ℝ) := (24*heatFee d)^d * baseBound d B

lemma hot_price (t : Hotter β d F) (a : Products β k N d B) (b : 0 < β) (h : 0 < d) :
    ‖expectation β k F‖ ≤ fee d B := by
  obtain ⟨G,g,v⟩ := t
  rw [funext v,expect_factor,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 24*β)]
  refine (mul_le_mul_of_nonneg_left (g.bound a b h le_rfl) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,fee]
  have y : 24*β*(heatFee d/β) = 24*heatFee d := by field_simp
  rw [y]

lemma power_pair (w : Wide N) (b : 0 < β) (c : Rated β f) (v : Rated β g)
    (p : Rated β h) (x y : Site N) (m : ℕ) :
    Hotter β (2+m) (fun U => (h x U:ℂ)^m * ((f x U:ℂ) * (g y U:ℂ))) := by
  induction m with
  | zero =>
    have a : Hotter β 0 (fun _ : Field N => 1) := ⟨_,Heated.empty,by simp⟩
    simpa using hot_add w b c x (hot_add w b v y a)
  | succ m ih =>
    simpa only [pow_succ',mul_assoc,Nat.add_assoc] using hot_add w b p x ih

lemma pay_remainder (w : Wide N) (b : 0 < β) (e : 0 < T) (c : Rated β f) (v : Rated β g)
    (p : Rated β h) (x y : Site N) (a : Products β k N (2+d) B)
    (r : ∀ U, F U = (↑(h x U / T):ℂ)^d * (f x U:ℂ)) :
    ‖pairRead β k F (fun U => (g y U:ℂ))‖ ≤ fee (2+d) B / T^d := by
  have z := hot_price (power_pair w b c v p x y d) a b (by omega)
  simp only [pairRead,r,Complex.ofReal_div,div_pow]
  simp only [← inv_mul_eq_div,mul_assoc]
  rw [expect_factor,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg e.le,
    inv_mul_eq_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right z (by positivity)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Scale -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {q : Spec}
def atten (β T : ℝ) (x : Site N) (U : Field N) := T*(1-dampLoss (β/T) x U)
def fullR (β : ℝ) (q : Spec) (x : Site N) (i : Axis) (U : Field N) :=
  responseR β x i q.side U / factorD q.order
def headR (β T : ℝ) (q : Spec) (x : Site N) (i : Axis) (U : Field N) :=
  term β T q x i U / factorD q.order

lemma att_rate (b : 0 < β) (t : 0 < T) : Rated β (atten (N:=N) β T) := by
  refine ⟨fun _ => continuous_const.mul (continuous_const.sub (exp_ct ..)),?_,?_⟩
  · intro x y U V h
    simp only [atten,dampLoss,localLoss,h]
  intro x U
  obtain ⟨_,l,g,_⟩ := exp_basic (mul_nonneg (div_pos b t).le (loss_nn x U))
  rw [atten,dampLoss,abs_mul,abs_of_pos t,abs_of_nonneg (sub_nonneg.mpr l)]
  exact (mul_le_mul_of_nonneg_left g t.le).trans_eq (by field_simp)

lemma limited_rate (b : 1 ≤ β) (t : 1 ≤ T) (q : Spec) (i : Axis) :
    Rated β (N:=N) (fun x => limitedR β T q x i) :=
  ⟨fun _ => lim_ct ..,fun h => dep_limit h β T q i,fun x U => (caps b t q x i U).2.1⟩
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Rate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma full_rate (b : 1 ≤ β) (q : Spec) (i : Axis) :
    Rated β (N:=N) (fun x => fullR β q x i) := by
  refine ⟨fun _ => (resp_ct ..).div_const _,?_,?_⟩
  · intro x y U V h
    obtain ⟨_,g,l⟩ := dep_axes h i q.side
    simp only [fullR,responseR,g,l]
  intro x U
  rw [fullR,abs_div,abs_of_pos (factor_pos _),div_le_iff₀ (factor_pos _)]
  exact (expense b x i q.side U).2.trans (by
    rw [mul_comm _ (factorD _)]
    exact mul_le_mul_of_nonneg_right (by unfold factorD; linarith [(Nat.cast_nonneg (α:=ℝ) q.order)])
      (mul_nonneg (by linarith) (loss_nn ..)))

lemma head_rate (b : 1 ≤ β) (t : 1 ≤ T) (q : Spec) (i : Axis) :
    Rated β (N:=N) (fun x => headR β T q x i) := by
  refine ⟨?_,?_,fun x U => (caps b t q x i U).1⟩
  · intro x
    have a := exp_ct (β/T) x
    have g := contract_cont x i (perpendicular i q.side)
    have v := resp_ct β x i q.side
    unfold headR term;fun_prop
  intro x y U V h
  obtain ⟨a,g,l⟩ := dep_axes h i q.side
  simp only [headR,term,responseR,dampLoss,a,g,l]

lemma remainder_eq (e : 0 < T) (β : ℝ) (q : Spec) (x : Site N) (i : Axis) (U : Field N) :
    (fullR β q x i U:ℂ) - (limitedR β T q x i U:ℂ) =
      ((atten β T x U / T : ℝ):ℂ)^q.order * (headR β T q x i U:ℂ) := by
  rw [← Complex.ofReal_sub,← Complex.ofReal_pow,← Complex.ofReal_mul]
  unfold atten
  rw [mul_div_cancel_left₀ _ e.ne']
  unfold fullR limitedR headR rest term
  congr 1;ring
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Reprice -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def rawLeg (β : ℝ) (q : Spec) (i : Axis) (x : Site N) (U : Field N) : ℂ :=
  fullR β q x i U
def cutLeg (β T : ℝ) (q : Spec) (i : Axis) (x : Site N) (U : Field N) : ℂ :=
  limitedR β T q x i U

lemma cut_pair {B : ℝ} {q : Spec} (w : Wide N) (b : 1 ≤ β) (e : 1 ≤ T)
    (a : Products β k N (2+q.order) B) (x y : Site N) (i : Axis) :
    (pairRead β k (cutLeg β T q i x) (cutLeg β T q i y)).re ≤
      (pairRead β k (rawLeg β q i x) (rawLeg β q i y)).re + 2 * (fee (2+q.order) B / T^q.order) := by
  have b₀ : 0 < β := by linarith
  have t : 0 < T := by linarith
  have u := pay_remainder w b₀ t (head_rate b e q i) (full_rate b q i) (att_rate b₀ t) x y a
    (F:=fun U => rawLeg β q i x U - cutLeg β T q i x U) (remainder_eq t β q x i)
  have v := pay_remainder w b₀ t (head_rate b e q i) (limited_rate b e q i) (att_rate b₀ t) y x a
    (F:=fun U => rawLeg β q i y U - cutLeg β T q i y U) (remainder_eq t β q y i)
  have f (z : Site N) : Continuous (rawLeg β q i z) :=
    Complex.continuous_ofReal.comp ((full_rate b q i).cont z)
  have g (z : Site N) : Continuous (cutLeg β T q i z) :=
    Complex.continuous_ofReal.comp (lim_ct ..)
  change ‖pairRead β k _ (rawLeg β q i y)‖ ≤ _ at u
  change ‖pairRead β k _ (cutLeg β T q i x)‖ ≤ _ at v
  rw [pair_minus β k (f x) (g x) (f y)] at u
  rw [pair_minus β k (f y) (g y) (g x),pair_swap β k (rawLeg β q i y),
    pair_swap β k (cutLeg β T q i y)] at v
  have r := (Complex.abs_re_le_norm _).trans u
  have s := (Complex.abs_re_le_norm _).trans v
  rw [Complex.sub_re] at r s
  linarith only [(abs_le.mp r).1,(abs_le.mp s).1]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## PostSign -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma scale_pair (β : ℝ) (k : ℤ) (z : ℝ) (F G : Field N → ℂ) :
    (pairRead β k (fun U => (z:ℂ)*F U) (fun U => (z:ℂ)*G U)).re =
      z^2 * (pairRead β k F G).re := by
  have h (U) : (z:ℂ)*F U*((z:ℂ)*G U) = ((z^2:ℝ):ℂ)*(F U * G U) := by
    rw [Complex.ofReal_pow];ring
  simp only [pairRead,h,expect_factor,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

lemma raw_sign {q : Spec} (b : 1 ≤ β) (k : ℤ) (g : (N 2).val = Plane.gap r 0)
    (p : i ≠ 2) (j : perpendicular i q.side ≠ 2) (m : LinkRP.margin (r+1) (8*n) x)
    (u v : Fin n) :
    (pairRead β k (rawLeg β q i (post N u 7)) (rawLeg β q i (post N v 0))).re ≤
      -(normRP β k (rawLeg β q i x))^2 := by
  let z : ℝ := (factorD q.order)⁻¹ * (300/16)
  have f (y : Site N) : rawLeg β q i y = fun U =>
      (z:ℂ) * reading β y (spatialSignal N b p j) U := by
    have a : rawLeg β q i y = fun U => (↑(factorD q.order) : ℂ)⁻¹ *
        (LeafTest.ward β i q.side).value y U := by
      funext U
      simp only [rawLeg,fullR,LeafTest.ward,LeafTest.response,responseR,
        Complex.ofReal_div,inv_mul_eq_div]
    rw [a,ward_read b p j]
    simp only [z,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,
      Complex.ofReal_ofNat,mul_assoc]
  rw [f,f,f,scale_pair,normRP_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow |z|,sq_abs,← mul_neg]
  exact mul_le_mul_of_nonneg_left (post_odd g _ (by linarith : 0 ≤ β) k m u v) (sq_nonneg _)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## FullSum -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
namespace Full
variable {d : Spec}
lemma mixed_pair (β : ℝ) (k : ℤ) (i : Axis) (T : ℝ) (d : Spec) (n : ℕ) :
    (expectation β k (fun U : Field N => (mixed β T d n i U : ℂ))).re =
    ∑ u : Fin n, ∑ v : Fin n, (pairRead β k (cutLeg β T d i (post N u 7))
      (cutLeg β T d i (post N v 0))).re := by
  let A := fun l (u : Fin n) => cutLeg β T d i (post N u l)
  have g (l : ℕ) (u : Fin n) : Continuous (A l u) := Complex.continuous_ofReal.comp (lim_ct ..)
  simp only [mixed,samples,line,Complex.ofReal_mul,Complex.ofReal_sum]
  change (pairRead β k (fun U => ∑ j, A 7 j U) (fun U => ∑ j, A 0 j U)).re = _
  have a : Continuous (fun U => ∑ j, A 0 j U) := continuous_finsetSum _ (fun j _ => g 0 j)
  rw [pair_sum β k (g 7) a,Complex.re_sum]
  apply sum_congr rfl
  intro u _
  rw [pair_swap,pair_sum β k (g 0) (g 7 u),Complex.re_sum]
  exact sum_congr rfl fun v _ => congrArg Complex.re (pair_swap β k (A 0 v) (A 7 u))

/-- Opposite post parities give the same sign for every cross term. The cost of removing the cutoff uses fixed-order product estimates. -/
lemma mixed_upper {B : ℝ} (b : 1 ≤ β) (w : Wide N) (e : 1 ≤ T)
    (h : (N 2).val = Plane.gap r 0) (p : i ≠ 2) (j : perpendicular i d.side ≠ 2)
    (a : Products β k N (2+d.order) B) (m : LinkRP.margin (r+1) (8*n) x) :
    (expectation β k (fun U : Field N => (mixed β T d n i U : ℂ))).re ≤
    (n:ℝ)^2 * (-(normRP β k (rawLeg β d i x))^2 + 2 * (fee (2+d.order) B / T^d.order)) := by
  rw [mixed_pair β k i T d]
  have q (u v : Fin n) := (cut_pair w b e a (post N u 7) (post N v 0) i).trans
    (add_le_add_left (raw_sign b k h p j m u v) _)
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => q u v).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc]

end Full
end YMCS.Marked.XJ.Match.Ward
end

/-! ## FullFinite -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
namespace Full
variable {d : Spec}
variable {B δ C : ℝ}
theorem finite_gain (b : 1 ≤ β) (w : Wide N) (h : (N 2).val = Plane.gap r 0)
    (p : i ≠ 2) (j : perpendicular i d.side ≠ 2) (l : 0 < d.order) (q : Products β k N (2+d.order) B)
    (m : LinkRP.margin (r+1) (8*n) x) (f : 0 < n)
    (y : 16*n ≤ (N 2).val) (z : 0 < δ) (u : 0 < a) (s : a ≤ 1)
    (v : δ ≤ (n:ℝ)*a) (c : 0 ≤ C) (g : Toll β k N n (1+C*a)) (e : 1 ≤ T) :
    normRP β k (rawLeg β d i x)^2 ≤ 2 * (fee (2+d.order) B / T^d.order) +
      (5+6*C)/δ * (a*Real.sqrt a)*T^2 := by
  let t := Real.sqrt a / ((n:ℝ)*T^2)
  have t₀ : a = (t*((n:ℝ)*T^2))^2 := by
    unfold t; rw [div_mul_cancel₀ _ (by positivity),Real.sq_sqrt u.le]
  have b₀ : 0 < β := by linarith
  have e₀ : 0 < T := by linarith
  exact balance f u s z v e₀ c rfl
    (mixed_lower w (test_wide w f) y p b₀ e₀ (show Valid β T d from ⟨b,e,l⟩) f t₀ u g)
    (mixed_upper b w e h p j q m)

end Full
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Spatial -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Full
/-- Uniform reflected-square estimate on an even time circle with positive physical margin. -/
theorem spatial_gain {ρ s : ℝ} (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, (w.sides 2).val = Plane.gap r 0 → ρ ≤ (d:ℝ)*w.a →
      ∀ x : Site w.sides, LinkRP.margin (r+1) d x → ∀ i : Axis, i ≠ 2 →
      ∀ side : Side, perpendicular i side ≠ 2 →
      normRP (beta 1 w.a) k ((LeafTest.ward (beta 1 w.a) i side).value x)^2 ≤ K * w.a^s := by
  obtain ⟨j,q,u⟩ := order_exists t
  obtain ⟨δ,C,b,c,e⟩ := thin_toll k h p
  obtain ⟨B,_,g⟩ := all_products k h (by omega : 0 < 2+2*j)
  have pos := factor_pos (2*j)
  refine ⟨(factorD (2*j))^2 * (2*|fee (2+2*j) B|+(5+6*C)/δ),by positivity,?_⟩
  filter_upwards [wide_eventually h,e,g,(spacing L).eventually (gt_mem_nhds zero_lt_one)]
    with w v z y f r d a l x m i ne side off
  have r₀ : 8*blocks δ w ≤ d := by
    have y₀ := le_of_mul_le_mul_right (z.2.2.trans l) w.pos
    exact_mod_cast y₀
  have m₀ : LinkRP.margin (r+1) (8*blocks δ w) x := by unfold LinkRP.margin at m ⊢;omega
  have n₀ : 1 ≤ capLevel w.a s := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    w.pos f.le (by linarith)
  let spec : Spec := ⟨2*j,side⟩
  have z₀ := Full.finite_gain (d:=spec) (small_step f.le) v a ne off
    (show 0 < 2*j by omega) y m₀ (blocks_pos δ w) z.2.1 b w.pos f.le
    (block_inside w δ) c z.1 n₀
  have z₁ := z₀.trans (balance_power (d:=j) w.pos f.le u)
  have g₀ : (LeafTest.ward (beta 1 w.a) i side).value x =
      fun U => (↑(factorD (2*j)) : ℂ) * rawLeg (beta 1 w.a) spec i x U := by
    funext U
    simp only [LeafTest.ward,LeafTest.response,rawLeg,fullR,responseR,spec,← Complex.ofReal_mul]
    rw [mul_div_cancel₀ _ pos.ne']
  rw [g₀,normRP_mul,Complex.norm_real,Real.norm_of_nonneg pos.le,mul_pow,
    mul_assoc ((factorD (2*j))^2)]
  exact mul_le_mul_of_nonneg_left z₁ (sq_nonneg _)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Auxiliary -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def edgeSite (ρ : ℝ) (w : Mesh 1) := LeafTest.edge (shortShape ρ w) (blocks ρ w)
end YMCS.Marked.XJ.Match.Ward
end
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
def correction (k : ℤ) (B : ℝ) := (‖anomaly k‖ / 4) * Real.sqrt B
lemma correction_nn (k : ℤ) (B : ℝ) : 0 ≤ correction k B := by unfold correction;positivity
end YMCS.Marked.XJ.Match.Ward
end

/-! ## SpatialLeg -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
variable {ρ s K B D : ℝ} {w : Mesh 1}
def LegBound (k : ℤ) (ρ s K : ℝ) (w : Mesh 1) :=
  ∀ p : Detector, Spatial p → normRP (beta 1 w.a) k
    ((LeafTest.ward (beta 1 w.a) p.dir p.side).value (edgeSite ρ w)) ≤
    K * w.a ^ s

lemma spatial_leg_estimate (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L, LegBound k ρ s K w := by
  let A := doubleArm L p
  let U := physicalArm h 0
  let V := physicalArm h 1
  have v := rect_limit A U V (spacing L)
  obtain ⟨K,a,u⟩ := spatial_gain k (rect_pos A U V) p (s:=s*2) (by linarith)
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  filter_upwards [v.eventually u] with w e i g
  have m : (shortShape ρ w 2).val = Plane.gap (2*blocks ρ w+7) 0 := paired_panel ..
  have o : LinkRP.margin (2*blocks ρ w+8) (blocks ρ w) (edgeSite ρ w) := by
    have y := LeafTest.edge_room (N:=shortShape ρ w) (d:=blocks ρ w) (paired_time ..)
    unfold edgeSite LinkRP.margin;unfold LinkRP.margin at y;omega
  have y := e _ _ m (block_inside w ρ) _ o i.dir g.1 i.side g.2
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg K) (Real.rpow_nonneg w.pos.le s))
  rw [mul_pow,Real.sq_sqrt a,← Real.rpow_mul_natCast w.pos.le,Nat.cast_ofNat]
  exact y

lemma current (z : LegBound k ρ s K w) (p : Detector) (a : Spatial p) :
    sharpAt k ρ w (LeafTest.ward (beta 1 w.a) p.dir p.side) ≤ K * w.a ^ s :=
  (sharp_center ..).trans (z p a)

lemma residual (u : Match.Panel k ρ D B w) (z : LegBound k ρ s K w)
    (t : s < 3/4) (p : Detector) (a : Spatial p) :
    sharpAt k ρ w (rawGap (beta 1 w.a) k p) ≤
      (K + correction k B) * w.a^s := by
  refine (sharp_sub k ρ w (LeafTest.ward _ p.dir p.side) _).trans ?_
  rw [add_mul]
  refine add_le_add (current z p a) ?_
  rw [sharp_scale,norm_div,Complex.norm_real,Real.norm_of_nonneg (beta_pos w).le]
  have v : w.a ≤ w.a^s := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge w.pos u.fine
      (show s ≤ 1 by linarith))
  refine (mul_le_mul_of_nonneg_left (u.raw_clover p.label)
    (div_nonneg (norm_nonneg _) (beta_pos w).le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left v (correction_nn ..))
  rw [beta,mul_one,div_div_eq_mul_div,correction]
  exact le_of_eq (by ring)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Products -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest

def spatialRate (a s : ℝ) : Entry → ℝ
  | .current .. | .mismatch .. => a^s
  | .clover p => Entry.rate a (.clover p)

variable {ρ s K B D : ℝ} {w : Mesh 1}

lemma spatial_leg (u : Match.Panel k ρ D B w) (z : LegBound k ρ s K w)
    (t : s < 3/4) (c : 0 ≤ K) (b : 0 ≤ D) (j : Entry) :
    sharpAt k ρ w (Entry.test (beta 1 w.a) k j) ≤
      (K + correction k B + Entry.allowance k D B) * spatialRate w.a s j := by
  have p := correction_nn k B
  have l := Entry.allowance_nn k D B
  have q := Real.rpow_nonneg w.pos.le s
  cases j with
  | clover d =>
    exact (Entry.bound b u (.clover d)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg c p)) (Entry.rate_pos w.pos _).le)
  | current d e =>
    exact (current z d e).trans (mul_le_mul_of_nonneg_right (by linarith) q)
  | mismatch d e =>
    exact (residual u z t d e).trans (mul_le_mul_of_nonneg_right (by linarith) q)

/-- The measured torus can have either time parity. Every spatial current or raw
discrepancy in this product gains every power below three quarters. -/
theorem spatial_products (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), TimeClear (blocks ρ w) S x →
      ∀ J : ι → Entry, ‖rawMoment k w S x J‖ ≤ A^S.card * ∏ i ∈ S, spatialRate w.a s (J i) := by
  obtain ⟨D,B,b,_,g⟩ := panels k h p
  obtain ⟨K,q,e⟩ := spatial_leg_estimate k h p t
  obtain ⟨C,c,r⟩ := reduce_all k h p
  let Y := K + correction k B + Entry.allowance k D B
  refine ⟨C*Y,mul_nonneg c (add_nonneg (add_nonneg q (correction_nn ..))
    (Entry.allowance_nn ..)),?_⟩
  filter_upwards [r,g,e] with w v u z α S x y J
  refine (v _ _ x y (fun i => Entry.test (beta 1 w.a) k (J i))).trans ?_
  refine le_trans (b:=∏ i ∈ S, C * (Y * spatialRate w.a s (J i))) ?_ ?_
  · exact prod_le_prod (fun _ _ => mul_nonneg c (Real.sqrt_nonneg _))
      (fun i _ => mul_le_mul_of_nonneg_left (spatial_leg u z t q b (J i)) c)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,mul_pow,mul_assoc]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Rotate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
lemma fan_cycle (U : Field N) (x : Site N) (i : Axis) (z : Corners) :
    fan (axisMap cyc U) (rotateNode x) i z = fan U x (cyc i) z := by
  have e (j : Axis) (t : Corners) :
      blades (axisMap cyc U) (rotateNode x) j t = blades U x (cyc j) t := by
    simp only [blades,leaf,face_map,Cyclic.turn_back,turn_path,plus,turn_node]
  rcases z with ⟨_|_,b⟩ <;> simp only [fan_next,fan_prev,e,plus]

lemma perp_cycle (i : Axis) (s : Side) :
    cyc (perpendicular i s) = perpendicular (cyc i) s := by
  rcases s with _|(_|_) <;> simp [perpendicular,plus]

lemma response_cycle (β : ℝ) (s : Side) (i : Axis) (U : Field N) (x : Site N) :
    (LeafTest.ward β (cyc.symm i) s).value (rotateNode x) (axisMap cyc U) =
      (LeafTest.ward β i s).value x U := by
  cases s <;> simp only [LeafTest.ward,LeafTest.response,contract,A,clover_cycle,turn_node,
    fan_cycle,flux,stripe,perp_cycle,Equiv.apply_symm_apply]

def roll (p : Detector) : Detector where
  label := backLabel p.label
  dir := cyc.symm p.dir
  side := p.side
  aligned := by
    have a : cyc.symm (perpendicular p.dir p.side) = perpendicular (cyc.symm p.dir) p.side :=
      cyc.injective (by simp [perp_cycle])
    rcases p.aligned with h|h <;> simp only [backLabel,h,a] <;>
      rcases le_total (cyc.symm p.dir) (perpendicular (cyc.symm p.dir) p.side) with l|l <;>
      simp [min_eq_left l,max_eq_right l,min_eq_right l,max_eq_left l]

lemma parity_cycle (i : Axis) (p : Label) : parity i (backLabel p) = parity (cyc i) p := by
  fin_cases i <;> fin_cases p <;> rfl
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Insert -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
def transverse (e : Axis) (p : Detector) := p.dir ≠ e ∧ perpendicular p.dir p.side ≠ e

inductive Insertion (e : Axis)
  | clover (p : Label)
  | current (p : Detector) (h : transverse e p)
  | mismatch (p : Detector) (h : transverse e p)

lemma roll_ok {e : Axis} {p : Detector} (h : transverse (cyc e) p) :
    transverse e (roll p) := by
  constructor
  · intro f
    apply h.1
    simpa only [roll,Equiv.apply_symm_apply] using congrArg cyc f
  intro f
  apply h.2
  simpa only [roll,perp_cycle,Equiv.apply_symm_apply] using congrArg cyc f

namespace Insertion
variable {e : Axis}
def test (β : ℝ) (k : ℤ) : Insertion e → LeafTest
  | .clover p => cloverAt β p
  | .current p _ => LeafTest.ward β p.dir p.side
  | .mismatch p _ => rawGap β k p

def cost (a s : ℝ) : Insertion e → ℝ
  | .clover p => if parity e p = -1 then Real.sqrt a else 1
  | .current .. | .mismatch .. => a^s

def cycle : Insertion (cyc e) → Insertion e
  | .clover p => .clover (backLabel p)
  | .current p h => .current (roll p) (roll_ok h)
  | .mismatch p h => .mismatch (roll p) (roll_ok h)

lemma cost_cycle (a s : ℝ) (J : Insertion (cyc e)) : cost a s J.cycle = cost a s J := by
  cases J <;> simp [cost,cycle,parity_cycle]

def asEntry : Insertion 2 → Entry
  | .clover p => .clover p
  | .current p h => .current p h
  | .mismatch p h => .mismatch p h

lemma cost_time (a s : ℝ) (J : Insertion 2) :
    spatialRate a s J.asEntry = cost a s J := by
  cases J <;> simp [spatialRate,cost,asEntry,Entry.rate,Entry.gain]

lemma test_time (β : ℝ) (k : ℤ) (J : Insertion 2) :
    Entry.test β k J.asEntry = test β k J := by cases J <;> rfl
end Insertion
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Covariant -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
variable {e : Axis} {ι : Type}
namespace Insertion

lemma test_cycle (β : ℝ) (k : ℤ) (J : Insertion (cyc e)) (x : Site N) (U : Field N) :
    (test β k J.cycle).value (rotateNode x) (axisMap cyc U) = (test β k J).value x U := by
  cases J with
  | clover p => exact Y_rotate β U x p
  | current p _ => exact response_cycle β p.side p.dir U x
  | mismatch p _ =>
    exact congrArg₂ (fun z t : ℂ => z - anomaly k / (β:ℂ) * t)
      (response_cycle β p.side p.dir U x) (Y_rotate β U x p.label)

lemma center_cycle (β : ℝ) (k : ℤ) (J : Insertion (cyc e)) (x : Site N) (U : Field N) :
    (test β k J.cycle).centered β k (rotateNode x) (axisMap cyc U) =
      (test β k J).centered β k x U := by
  unfold LeafTest.centered center
  rw [test_cycle,same_expectation (axis_law cyc) (fun U => density_cycle U β k) _
    ((test β k J.cycle).cont _)]
  simp only [test_cycle]

def read (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site N) (J : ι → Insertion e) :=
  centeredProduct β k S x (fun i => test β k (J i))

lemma read_cycle (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site N) (J : ι → Insertion (cyc e)) :
    read β k S (rotateNode ∘ x) (cycle ∘ J) = read β k S x J := by
  have c : Continuous (fun U => ∏ i ∈ S, (test β k (J i).cycle).centered β k (rotateNode (x i)) U) :=
    continuous_finsetProd _ fun i _ => (test β k (J i).cycle).center_cont _ _ _
  simp only [read,centeredProduct,moment,Function.comp_apply]
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U β k) _ c]
  simp only [center_cycle]

end Insertion
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Axes -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open Insertion
variable {ρ s : ℝ} {e : Axis}
def ClearAlong (e : Axis) (d : ℕ) {ι : Type} (S : Finset ι) (x : ι → Site N) :=
  4*d+10 ≤ (N e).val ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 4*d+10 ≤ (x i e - x j e).val

def AxisEstimate (k : ℤ) (L : Period) (ρ s : ℝ) (e : Axis) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
    ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), ClearAlong e (blocks ρ w) S x →
    ∀ J : ι → Insertion e,
      ‖Insertion.read (beta 1 w.a) k S x J‖ ≤ A^S.card * ∏ i ∈ S, Insertion.cost w.a s (J i)

lemma time_estimate (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/4) :
    AxisEstimate k L ρ s 2 := by
  obtain ⟨A,c,g⟩ := spatial_products k h p t
  refine ⟨A,c,?_⟩
  filter_upwards [g] with w y ι S x m J
  simpa only [rawMoment,trial,Function.comp_apply,test_time,cost_time,Insertion.read] using
    y ι S x m (asEntry ∘ J)

lemma rotate_period (L : Period) :
    Tendsto rotateGrid (approach thermalNode L) (approach thermalNode (L ∘ cyc)) := by
  have v : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L) (approach thermalNode L) :=
    tendsto_id
  exact tendsto_comap_iff.mpr ((tendsto_comap_iff.mp v).fst_nhds.prodMk_nhds
      (tendsto_pi_nhds.mpr fun d => period_at v (cyc d)))

lemma clear_cycle {ι : Type} (w : Mesh 1) (S : Finset ι) (x : ι → Site w.sides)
    (m : ClearAlong (cyc e) (blocks ρ w) S x) :
    ClearAlong e (blocks ρ (rotateGrid w)) S (rotateNode ∘ x) := m

lemma AxisEstimate.rotate (u : AxisEstimate k (L ∘ cyc) ρ s e) :
    AxisEstimate k L ρ s (cyc e) := by
  obtain ⟨A,c,g⟩ := u
  have y := rotate_period L
  refine ⟨A,c,?_⟩
  filter_upwards [y.eventually g] with w z ι S x m J
  have h := z ι S (rotateNode ∘ x) (clear_cycle w S x m) (Insertion.cycle ∘ J)
  change ‖Insertion.read (beta 1 w.a) k S (rotateNode ∘ x) (Insertion.cycle ∘ J)‖ ≤
      A^S.card * ∏ i ∈ S, Insertion.cost w.a s ((J i).cycle) at h
  rw [read_cycle] at h
  simp only [cost_cycle] at h
  exact h

/-- Choose any common separation axis. Both detector indices must be
transverse to that axis. No parity requirement on the measured counts. -/
theorem all_axes_gain (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/4) (e : Axis) :
    AxisEstimate k L ρ s e := by
  fin_cases e
  · exact (time_estimate k (L:=L ∘ cyc) (fun i => h (cyc i)) p t).rotate
  · exact (time_estimate k (L:=(L ∘ cyc) ∘ cyc) (fun i => h (cyc (cyc i))) p t).rotate.rotate
  exact time_estimate k h p t
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Little -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
variable {ρ s : ℝ}

/-- Directly on the observable used for matching, including moving orientations. -/
theorem residue_bound (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ J : Detector, Spatial J → residueSquare k ρ w J ≤ A*w.a^s := by
  have m : s/2 < 3/4 := by linarith
  obtain ⟨D,B,_,_,g⟩ := panels k h p
  obtain ⟨K,_,e⟩ := spatial_leg_estimate k h p m
  refine ⟨(K+correction k B)^2,sq_nonneg _,?_⟩
  filter_upwards [g,e] with w u z J v
  have a := pow_le_pow_left₀ (sharp_nn ..) (residual u z m J v) 2
  rw [mul_pow,← Real.rpow_mul_natCast w.pos.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  exact a

/-- The raw matching square divided by any fixed power below 3/2 tends to zero for spatial detectors. -/
theorem residue_limit {α : Type*} {G : Filter α} {w : α → Mesh 1}
    (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/2)
    (a : Tendsto w G (approach thermalNode L)) (J : α → Detector)
    (v : ∀ᶠ j in G, Spatial (J j)) :
    Tendsto (fun j => residueSquare k ρ (w j) (J j) / (w j).a^s) G (𝓝 0) := by
  obtain ⟨r,l,u⟩ := exists_between t
  obtain ⟨A,_,g⟩ := residue_bound k h p u
  have q : Tendsto (fun j => A * (w j).a^(r-s)) G (𝓝 0) := by
    have d := (((spacing L).comp a).rpow_const (Or.inr (sub_pos.mpr l).le)).const_mul A
    simpa only [Function.comp_def,Real.zero_rpow (sub_pos.mpr l).ne',mul_zero] using d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q ?_ ?_
  · exact Eventually.of_forall fun j => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (w j).pos.le s)
  filter_upwards [a.eventually g,v] with j e f
  rw [Real.rpow_sub (w j).pos,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (e _ f) (Real.rpow_nonneg (w j).pos.le s)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Reflect -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
lemma site_twice (x : Site N) : reflectSite (reflectSite x) = x := by
  funext i
  by_cases a : i = 2
  · subst i; simp [reflectSite,rev,Half.mirror]
  simp [reflectSite,rev,Half.mirror,a]

lemma mirror_loss (x : Site N) (U : Field N) :
    localLoss x (reflectField U) = localLoss (reflectSite x) U := by
  simp only [localLoss,Corners,Fintype.sum_prod_type,blades,reflectField,reflectSite,leaf_mirror,rev_leaf]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool,maybeInv,Half.flip]
  split_ifs <;> simp only [reverse_loss,Bool.not_true,Bool.not_false] <;> ring

def opposite (f : Site N → Field N → ℝ) (x : Site N) (U : Field N) :=
  f (reflectSite x) (reflectField U)

lemma Rated.opposite {f : Site N → Field N → ℝ} (z : Rated β f) :
    Rated β (opposite f) := by
  refine ⟨fun x => (z.cont (reflectSite x)).comp ?_,?_,?_⟩
  · exact reflect_cont
  · intro x y U V h
    apply z.dep
    intro j t
    have a (u v : Bool) : leaf U x (j+1) (j+2) u v = leaf V y (j+1) (j+2) u v :=
      h j (u,v)
    simp only [blades,reflectField,leaf_mirror,rev_leaf]
    change maybeInv 2 j (leaf U (reflectSite (reflectSite x)) _ _ _ _) =
      maybeInv 2 j (leaf V (reflectSite (reflectSite y)) _ _ _ _)
    rw [site_twice,site_twice,a]
  intro x U
  have a := z.bound (reflectSite x) (reflectField U)
  rw [mirror_loss,site_twice] at a
  exact a
end YMCS.Marked.XJ.Match.Ward
end

/-! ## MixedTail -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
variable {B : ℝ}
def err (β T : ℝ) (q : Spec) (i : Axis) (x : Site N) (U : Field N) :=
  (fullR β q x i U - limitedR β T q x i U) / 2

lemma err_rate (b : 1 ≤ β) (e : 1 ≤ T) (q : Spec) (i : Axis) :
    Rated β (N:=N) (err β T q i) := by
  have c := full_rate (N:=N) b q i
  have t := limited_rate (N:=N) b e q i
  refine ⟨fun x => ((c.cont x).sub (t.cont x)).div_const _,?_,?_⟩
  · intro x y U V h
    exact congrArg (fun z : ℝ => z/2) (congrArg₂ (· - ·) (c.dep h) (t.dep h))
  intro x U
  rw [err,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (abs_sub ..).trans ((add_le_add (c.bound x U) (t.bound x U)).trans_eq (by ring))

lemma err_rp (w : Wide N) (b : 1 ≤ β) (e : 1 ≤ T) (q : Spec) (i : Axis)
    (a : Products β k N (2+q.order) B) (x : Site N) :
    normRP β k (fun U => (err β T q i x U:ℂ)) ≤ Real.sqrt (fee (2+q.order) B / T^q.order) := by
  have h := err_rate (N:=N) b e q i
  have t : 0 < T := by linarith
  have p : 0 < β := by linarith
  have f : Rated β (N:=N) (fun x U => headR β T q x i U / 2) := by
    have r := head_rate (N:=N) b e q i
    refine ⟨fun y => (r.cont y).div_const _,fun z => congrArg (· / 2) (r.dep z),?_⟩
    intro y U
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (r.bound y U)
  have z := pay_remainder w p t f h.opposite (att_rate p t) x (reflectSite x) a
    (F:=fun U => (err β T q i x U:ℂ)) (by
      intro U
      rw [err,Complex.ofReal_div,Complex.ofReal_sub,remainder_eq t,Complex.ofReal_div
        (headR β T q x i U),mul_div_assoc])
  apply Real.sqrt_le_sqrt
  apply (Complex.re_le_norm _).trans
  simpa only [innerRP,pairRead,Complex.conj_ofReal,opposite,site_twice] using z
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Truncation -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
/-- Bounded local Ward representative including its contact term. The normalization restores the units of the bare Ward force. -/
def boundedWard (β T : ℝ) (d : ℕ) (p : Detector) : LeafTest where
  value x U := (↑(factorD d) : ℂ) * cutLeg β T ⟨d,p.side⟩ p.dir x U
  cont _ := continuous_const.mul (Complex.continuous_ofReal.comp (lim_ct ..))
  shift x v U := by
    unfold cutLeg
    rw [dep_limit (x:=x) (y:=x+v) (U:=slide v U) (V:=U) ?_]
    intro j z
    simp only [blades,leaf,path_slide,face_slide,addr_back]
    rfl
  localize x y U V h := by unfold cutLeg;rw [dep_limit h]

lemma bounded_size (b : 1 ≤ β) (t : 1 ≤ T) (d : ℕ) (p : Detector) (x : Site N) (U : Field N) :
    ‖(boundedWard β T d p).value x U‖ ≤ factorD d * T := by
  simp only [boundedWard,cutLeg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (factor_pos _).le,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (caps b t ⟨d,p.side⟩ x p.dir U).2.2 (factor_pos _).le

def boundedGap (β T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) :=
  (boundedWard β T d p).sub ((cloverAt β p.label).scale (anomaly k / (β:ℂ)))

lemma gap_diff (β T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) (x : Site N) :
    ((rawGap β k p).sub (boundedGap β T d k p)).value x =
      fun U => (↑(2*factorD d : ℝ):ℂ) * (err β T ⟨d,p.side⟩ p.dir x U:ℂ) := by
  funext U
  simp only [rawGap,boundedGap,LeafTest.sub,sub_sub_sub_cancel_right,
    boundedWard,cutLeg,err,fullR,LeafTest.ward,LeafTest.response,responseR,
    ← Complex.ofReal_mul,← Complex.ofReal_sub]
  congr 1
  have h := (factor_pos d).ne'
  field_simp

lemma gap_tail {ρ B : ℝ} {w : Mesh 1} (b : 1 ≤ beta 1 w.a) (e : 1 ≤ T)
    (v : Wide (shortShape ρ w)) (g : Products (beta 1 w.a) k (shortShape ρ w) (2+d) B)
    (p : Detector) :
    sharpAt k ρ w ((rawGap (beta 1 w.a) k p).sub (boundedGap (beta 1 w.a) T d k p))^2 ≤
      (2*factorD d)^2 * |fee (2+d) B| / T^d := by
  have z := sharp_center k ρ w ((rawGap (beta 1 w.a) k p).sub
    (boundedGap (beta 1 w.a) T d k p))
  have u : 0 < 2*factorD d := mul_pos (by norm_num) (factor_pos d)
  rw [gap_diff,normRP_mul,Complex.norm_real,Real.norm_of_nonneg u.le] at z
  have j := err_rp v b e ⟨d,p.side⟩ p.dir g (edge (shortShape ρ w) (blocks ρ w))
  have a := z.trans (mul_le_mul_of_nonneg_left j u.le)
  have q : 0 ≤ T := by linarith
  refine (pow_le_pow_left₀ (sharp_nn ..) a 2).trans ?_
  rw [mul_pow,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.sq_sqrt' ]
  exact max_le (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Cutoff -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
variable {ρ η : ℝ} {α : Type*} {H : Filter α} {w : α → Mesh 1}
def trimmed (η : ℝ) (d : ℕ) (k : ℤ) (w : Mesh 1) (p : Detector) :=
  boundedGap (beta 1 w.a) (w.a^(-η)) d k p
def original (k : ℤ) (w : Mesh 1) (p : Detector) :=
  rawGap (beta 1 w.a) k p

/-- All six clover labels and either ordering, even for a mesh-dependent detector. -/
theorem trim_limit (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : 0 < η)
    (y : 8 < η * d) (v : Tendsto w H (approach thermalNode L)) (J : α → Detector) :
    Tendsto (fun j => sharpAt k ρ (w j)
      ((original k (w j) (J j)).sub (trimmed η d k (w j) (J j)))^2 / (w j).a^8) H (𝓝 0) := by
  let A := doubleArm L p
  let U := physicalArm h 0
  let V := physicalArm h 1
  have r := (rect_limit A U V (spacing L)).comp v
  have f := rect_pos A U V
  obtain ⟨B,_,g⟩ := all_products k f (by omega : 0 < 2+d)
  let C := (2*factorD d)^2 * |fee (2+d) B|
  have q : Tendsto (fun j => C * (w j).a^(η*d-8)) H (𝓝 0) := by
    have l := (((spacing L).comp v).rpow_const (Or.inr (sub_pos.mpr y).le)).const_mul C
    simpa only [Function.comp_def,Real.zero_rpow (sub_pos.mpr y).ne',mul_zero] using l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q ?_ ?_
  · exact Eventually.of_forall fun j => div_nonneg (sq_nonneg _) (pow_nonneg (w j).pos.le _)
  filter_upwards [r.eventually g,r.eventually (wide_eventually f),
    ((spacing L).comp v).eventually (gt_mem_nhds zero_lt_one)] with j m z l
  have a := (w j).pos
  have t₀ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos a l.le (neg_nonpos.mpr t.le)
  have u := gap_tail (w:=w j) (ρ:=ρ) (small_step l.le) t₀ z m (J j)
  refine (div_le_div_of_nonneg_right u (pow_nonneg a.le 8)).trans_eq ?_
  rw [← Real.rpow_mul_natCast a.le,neg_mul,Real.rpow_neg a.le,div_inv_eq_mul,
    Real.rpow_sub a,Real.rpow_ofNat,← mul_div_assoc]
end YMCS.Marked.XJ.Match.Ward
end

/-! ## Equivalence -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Ward
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}
open LeafTest
lemma sharp_return (k : ℤ) (ρ : ℝ) (w : Mesh 1) (A B : LeafTest) :
    sharpAt k ρ w A ≤ sharpAt k ρ w B + sharpAt k ρ w (A.sub B) := by
  have c : B.sub (B.sub A) = A := by
    cases A
    cases B
    simp [LeafTest.sub]
  rw [sharp_rev k ρ w A B]
  simpa only [c] using sharp_sub k ρ w B (B.sub A)

variable {ρ η : ℝ} {α : Type*} {H : Filter α} {w : α → Mesh 1}

lemma compare_zero (k : ℤ) (ρ : ℝ) (A B : α → LeafTest)
    (m : Tendsto (fun j => sharpAt k ρ (w j) (B j)^2 / (w j).a^8) H (𝓝 0))
    (z : Tendsto (fun j => sharpAt k ρ (w j) ((A j).sub (B j))^2 / (w j).a^8) H (𝓝 0)) :
    Tendsto (fun j => sharpAt k ρ (w j) (A j)^2 / (w j).a^8) H (𝓝 0) := by
  have u := (m.add z).const_mul 2
  rw [zero_add,mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u ?_ ?_
  · exact fun j => div_nonneg (sq_nonneg _) (pow_nonneg (w j).pos.le _)
  intro j
  dsimp only
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (w j).pos.le _)
  apply (pow_le_pow_left₀ (sharp_nn ..) (sharp_return k ρ (w j) (A j) (B j)) 2).trans
  linarith only [sq_nonneg (sharpAt k ρ (w j) (B j) -
    sharpAt k ρ (w j) ((A j).sub (B j)))]

/-- Exact reduction of the rescaled matching test to bounded local Ward representatives.
There is no restriction on the orientation of the detector in this theorem. -/
theorem trim_iff (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : 0 < η)
    (y : 8 < η * d) (v : Tendsto w H (approach thermalNode L)) (J : α → Detector) :
    Tendsto (fun j => residueSquare k ρ (w j) (J j) / (w j).a^8) H (𝓝 0) ↔
    Tendsto (fun j => sharpAt k ρ (w j) (trimmed η d k (w j) (J j))^2 /
      (w j).a^8) H (𝓝 0) := by
  let A j := original k (w j) (J j)
  let B j := trimmed η d k (w j) (J j)
  have z := trim_limit k h p t y v J
  constructor
  · intro g
    exact compare_zero k ρ B A g (z.congr fun j => by rw [sharp_rev])
  intro g
  exact compare_zero k ρ A B g z
end YMCS.Marked.XJ.Match.Ward
end
