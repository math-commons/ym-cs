import CrossTraceYoung

/-!
# Repeat a nonnegative mask through a periodic lattice

The polynomial transfer gate reads both one insertion and a full power
of the marked matrix. The gate is constructed at the actual shape.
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

open YMCS.Five.Exterior.Strip.Cutoff
open Words Torus.ShortTrace WilsonSlice Matrix
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped MatrixOrder
variable {N : Shape} {β : ℝ} {k : ℤ} {d j r : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]

def cylinder (e : (N 2).val = d+1) (u : Tape (Links N) d) : Mask (Field N) :=
  (Words.forward (Plane.Line N) d u).pull (p:=fun U => openAt (slices e U))
    ((show Measurable (fun a : Ribbon N d => openAt a) by unfold openAt; fun_prop).comp
      (slices_cont e).measurable)

lemma cylinder_read (e : (N 2).val = d+1) (u : Tape (Links N) d) (U : Field N) :
    (cylinder e u).f U = ∏ i, (u i).f (Plane.links e U i) :=
  forward_read u (openAt (slices e U))

set_option maxHeartbeats 600000 in
theorem cylinder_identity {p : 0 ≤ β} {F : AllMat (Row N) → WilsonSlice.Mat J}
    {h : Amplifies (fun z => z^r) F} (e : (N 2).val = d+1)
    (T : Gate (Plane.model p j h) I) (u : Tape (Links N) d) :
    let P := fun w => T.value (sides N) (Five.Exterior.Strip.Cutoff.slice (Plane.Line N) w)
    trace (Words.chain P d u) = measuredCharge β j r (cylinder e u) := by
  dsimp only
  rw [← forward_value,T.cyclic]
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) d) :=
    split_law e
  rw [← q.integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  change (cylinder e u).f U • (Plane.model p j h).walk (Plane.links e U) (Plane.line e U) = _
  rw [charged_identity e]

variable [DecidableEq I]

lemma constant_chain {X : Type} (P : X → WilsonSlice.Mat I) (x : X) (d : ℕ) :
    Words.chain P d (fun _ => x) = (P x)^(d+1) := by
  induction d with
  | zero => rw [Words.chain,pow_one]
  | succ d ih => rw [Words.chain,ih,pow_succ _ (d+1)]

def firstMask (f : Mask (Links N)) (d : ℕ) : Tape (Links N) d :=
  fun i => if i = 0 then f else .empty

lemma first_chain (P : Mask (Links N) → WilsonSlice.Mat I) (f : Mask (Links N)) (d : ℕ) :
    Words.chain P d (firstMask f d) = (P .empty)^d * P f := by
  cases d with
  | zero => simp [Words.chain,firstMask]
  | succ d =>
    rw [Words.chain]
    simp only [firstMask,Fin.succ_ne_zero,if_false,if_true,constant_chain]

lemma first_read (e : (N 2).val = d+1) (f : Mask (Links N)) (U : Field N) :
    (cylinder e (firstMask f d)).f U = f.f (Plane.links e U 0) := by
  simp [cylinder_read,Fin.prod_univ_succ,firstMask,Mask.empty]

set_option maxHeartbeats 1500000 in
theorem polynomial_repeat (p : 0 ≤ β) (k : ℤ) (j : ℕ) (e : (N 2).val = d+1)
    (f : Mask (Links N)) {u : ℝ} (a : 0 ≤ u) :
    ((d:ℝ)+1) * u * (measuredCharge β j k.natAbs (cylinder e (firstMask f d))).re ≤
      (d:ℝ) * Chart.signedSum β k.natAbs j N +
        u^(d+1) * (measuredCharge β j k.natAbs (cylinder e (fun _ => f))).re := by
  obtain ⟨J,l,b,c,F,h,_⟩ := unpaired (filled (Row N)) k.natAbs
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (Plane.model (N:=N) p j h)
  let P := fun w => T.value (sides N) (Five.Exterior.Strip.Cutoff.slice (Plane.Line N) w)
  have w (v : Tape (Links N) d) :
      trace (Words.chain P d v) = measuredCharge β j k.natAbs (cylinder e v) :=
    cylinder_identity e T v
  have z : (T.heat (sides N) ^ (d+1)).trace.re = Chart.signedSum β k.natAbs j N := by
    rw [Chart.signedSum,Plane.charged e p j h,T.trace_powers]
  rw [← w,← w,first_chain,constant_chain,← z]
  exact trace_young (T.positive (μ:=sides N)) (mask_positive T _)
    d a

def maskReal (β : ℝ) (k : ℤ) (f : Mask (Field N)) (j : ℕ) :=
  (measuredCharge β j k.natAbs f).re / Chart.signedSum β k.natAbs j N

lemma real_mask (β : ℝ) (k : ℤ) (f : Mask (Field N)) :
    readReal β k f.f = (expected β k f).re := by
  unfold readReal expectation expected
  simp only [Complex.real_smul,mul_comm (Torus.density _ _ _)]

theorem mask_limit (p : 0 ≤ β) (k : ℤ) (f : Mask (Field N)) :
    Tendsto (maskReal β k f) atTop (𝓝 (readReal β k f.f)) := by
  let Z := fun j => measuredCharge β j k.natAbs f / (Chart.signedSum β k.natAbs j N : ℂ)
  let y := ∫ z, f.f z • fullLaw β k z ∂prior N
  have h : Tendsto Z atTop (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (.of_forall fun j => ?_) (variation_limit p k N))
    rw [dist_eq_norm]
    exact compare_laws β k f j
  have e : readReal β k f.f = y.re := by
    rw [real_mask,expected_sign p]
    split
    · exact Complex.conj_re _
    · rfl
  rw [e]
  refine (Complex.continuous_re.continuousAt.tendsto.comp h).congr fun j => ?_
  have r := signed_pos p k.natAbs j N
  simp [Z,maskReal,Complex.div_re]
  field_simp

theorem mask_repeat (p : 0 ≤ β) (k : ℤ) (e : (N 2).val = d+1)
    (f : Mask (Links N)) {u : ℝ} (a : 0 ≤ u) :
    ((d:ℝ)+1) * u * readReal β k (fun U => f.f (Plane.links e U 0)) ≤
      (d:ℝ) + u^(d+1) * readReal β k (fun U => ∏ i, f.f (Plane.links e U i)) := by
  have h := (mask_limit p k (cylinder e (firstMask f d))).const_mul (((d:ℝ)+1)*u)
  have w := ((mask_limit p k (cylinder e (fun _ => f))).const_mul (u^(d+1))).const_add (d:ℝ)
  have t : ∀ j, ((d:ℝ)+1) * u * maskReal β k (cylinder e (firstMask f d)) j ≤
      (d:ℝ) + u^(d+1) * maskReal β k (cylinder e (fun _ => f)) j := by
    intro j
    simp only [maskReal,← mul_div_assoc]
    have s := signed_pos p k.natAbs j N
    rw [div_le_iff₀ s,add_mul _ _ (Chart.signedSum β k.natAbs j N),div_mul_cancel₀ _ s.ne']
    exact polynomial_repeat p k j e f a
  have r := le_of_tendsto_of_tendsto' h w t
  have y : (cylinder e (firstMask f d)).f = fun U => f.f (Plane.links e U 0) :=
    funext (first_read e f)
  have z : (cylinder e (fun _ => f)).f = fun U => ∏ i, f.f (Plane.links e U i) :=
    funext (cylinder_read _ _)
  rwa [y,z] at r

end YMCS.Marked.XJ.Match.Cross.Gram.Board
