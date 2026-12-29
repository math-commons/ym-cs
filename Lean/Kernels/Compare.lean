import Means
import SchurUnique
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open YM.Next.Free (Flight)
open YM.RG (KernelChoices)
variable {β τ : ℝ}

def scaled (β : ℝ) (C : Schur.Cov M) (a : Angle M) := Schur.value β C a / β

structure Compares (h : Fits M n) (β : ℝ) (C : Schur.Cov M) (H : Metric4 n) : Prop where
  pos : ∀ U, 0 ≤ cost4 H U
  lower : ∀ U, (copies h : ℝ) * scaled β C (down h U) ≤ cost4 H U
  upper : ∀ u, cost4 H (up h u) ≤ (copies h : ℝ) * scaled β C u

lemma initial (h : Fits M n) (hb : 0 < β) : Compares h β (Schur.wilson M) 1 := by
  refine ⟨fun u => ?_,fun u => ?_,fun a => ?_⟩
  · rw [face_value,one_mulVec]; exact sqpos _
  · rw [scaled,Schur.wilson_value hb.le,mul_div_cancel_left₀ _ hb.ne']
    exact seed_low _ _
  · rw [scaled,Schur.wilson_value hb.le,mul_div_cancel_left₀ _ hb.ne']
    exact seed_up _ _

lemma accounting (h : Fits M n) (l : ℕ+) (hb : 0 < β) (C : Schur.Cov (fine l M))
    (a : Angle M) (v : Angle (fine l M)) :
    copies h * (Schur.block β τ C a v / (β/l.val)) =
      copies (bigger l h) * scaled β C v +
      τ⁻¹ * (copies h * Schur.links (a - (grid l M).full v)) := by
  have p : (l.val : ℝ) ≠ 0 := by exact_mod_cast l.property.ne'
  rw [Schur.block, scaled, magnify l h, Nat.cast_mul,add_div]
  have e : β / (l.val : ℝ) ≠ 0 := div_ne_zero hb.ne' p
  rw [div_eq_mul_inv (β / _),mul_assoc (β / _),mul_div_cancel_left₀ _ e]
  rw [div_div_eq_mul_div, div_eq_mul_inv]
  ring

variable {P : Flight 4 4} {k : KernelChoices} {h : Fits M n}
  {H : Metric4 (n*P.L)} {C : Schur.Cov (fine P.L M)}

lemma recover (hb : 0 < β) (ht : 0 < τ) (pen : k.penalty = τ⁻¹)
    (q : Compares (bigger P.L h) β C H) (a : Angle M) (v : Angle (fine P.L M)) :
    ∃ φ : form 0 n, energy4 (stepData P k n) H (up h a - d 0 n *ᵥ φ) (up (bigger P.L h) v) ≤
      copies h * (Schur.block β τ C a v / (β/P.L.val)) := by
  let ψ := -(grid P.L M).leg v
  refine ⟨fun X => (ψ (proj h X.1)).re, ?_⟩
  have diff : a - grad (Prediction.d M) ψ - (grid P.L M).straight v = a - (grid P.L M).full v := by
    rw [Grid.detour]; funext x i
    simp only [Pi.sub_apply,ψ,grad,Pi.neg_apply,show (grid P.L M).D = Prediction.d M from rfl]
    ring
  rw [energy4,← up_grad h ψ, upMean P k h,← up_sub,← up_sub,diff,accounting h _ hb]
  apply add_le_add (q.upper _)
  change k.penalty * _ ≤ _
  rw [pen]
  exact mul_le_mul_of_nonneg_left (edges_high _ _) (inv_pos.mpr ht).le

lemma project_block (hb : 0 < β) (ht : 0 < τ) (hc : Schur.Positive C) (pen : k.penalty = τ⁻¹)
    (q : Compares (bigger P.L h) β C H) (a : form 1 n) (U : form 1 (n*P.L)) :
    ∃ v : Angle (fine P.L M), (grid P.L M).slice v ∧
      curl (Prediction.d _) v = curl (Prediction.d _) (down (bigger P.L h) U) ∧
      copies h * (Schur.block β τ C (down h a) v / (β/P.L.val)) ≤ energy4 (stepData P k n) H a U := by
  let u := down (bigger P.L h) U
  obtain ⟨v,sv,cv,fv⟩ := (grid P.L M).fit u 0
  have e : scaled β C v = scaled β C u := by
    unfold scaled Schur.value Schur.action
    rw [Schur.same_faces hc β (u := v) (v := u) cv]
  have f : (grid P.L M).full v = (grid P.L M).straight u := by
    rw [fv,show grad (grid P.L M).D 0 = 0 from by funext x i; simp [grad],add_zero]
  refine ⟨v,sv,cv,?_⟩
  rw [accounting h _ hb, energy4,e,f]
  apply add_le_add (q.lower _)
  change _ ≤ k.penalty * _
  rw [pen]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr ht).le
  have b := edges_low h (a - mean (stepData P k n) *ᵥ U)
  rw [down_sub,downMean] at b
  exact b
variable {G : Metric4 n} {A : Matrix (Body 1 (n*P.L)) (Body 1 n) ℝ}

lemma transfer (hb : 0 < β) (ht : 0 < τ) (hc : Schur.Positive C) (pen : k.penalty = τ⁻¹)
    (q : Compares (bigger P.L h) β C H) (t : Inputs (stepData P k n) A H G)
    (hs : Hᵀ = H) :
    Compares h (β/P.L.val) (Schur.step P.L M τ C) G := by
  refine ⟨next_pos t hs q.pos, fun U => ?_, fun a => ?_⟩
  · obtain ⟨v,sv,_,low⟩ := project_block hb ht hc pen q U (A *ᵥ U)
    rw [attains t hs] at low
    refine le_trans ?_ low
    apply mul_le_mul_of_nonneg_left _ (copies_pos h).le
    exact div_le_div_of_nonneg_right
      ((Schur.position_minimum hb ht hc _).2 ⟨v,sv,rfl⟩) (by positivity)
  · obtain ⟨v,_,e⟩ := (Schur.position_minimum hb ht hc a).1
    obtain ⟨φ,high⟩ := recover hb ht pen q a v
    have b := bound t hs q.pos (up h a - d 0 n *ᵥ φ) (up (bigger P.L h) v)
    rw [gauge] at b
    rw [e] at high
    exact b.trans high

lemma project_attains (hb : 0 < β) (ht : 0 < τ) (hc : Schur.Positive C) (pen : k.penalty = τ⁻¹)
    (q : Compares (bigger P.L h) β C H) (t : Inputs (stepData P k n) A H G)
    (hs : Hᵀ = H) {a : Angle M} (ha : Schur.RealField a) :
    ∃ v : Angle (fine P.L M), curl (Prediction.d _) v =
      curl (Prediction.d _) (down (bigger P.L h) (A *ᵥ up h a)) ∧
      Schur.block β τ C a v = Schur.value (β/P.L.val) (Schur.step P.L M τ C) a := by
  obtain ⟨v,sv,cv,low⟩ := project_block hb ht hc pen q (up h a) (A *ᵥ up h a)
  rw [attains t hs, down_up h ha] at low
  refine ⟨v,cv,le_antisymm ?_ ((Schur.position_minimum hb ht hc _).2 ⟨v,sv,rfl⟩)⟩
  have b := le_of_mul_le_mul_left (low.trans ((transfer hb ht hc pen q t hs).upper a)) (copies_pos h)
  exact (div_le_div_iff_of_pos_right (show 0 < β/(P.L.val:ℝ) by positivity)).mp b
/-- Uniqueness of the minimizing curl even without a tree hypothesis on
the other minimizer. Only the Fourier equality conditions are used. -/
lemma same_curl {D : Schur.Cov (fine l M)} (hb : 0 < β) (ht : 0 < τ)
    (hc : Schur.Positive D) {a : Angle M} {u v : Angle (fine l M)}
    (hu : Schur.block β τ D a u = Schur.value (β/l.val) (Schur.step l M τ D) a)
    (hv : Schur.block β τ D a v = Schur.value (β/l.val) (Schur.step l M τ D) a) :
    curl (Prediction.d _) u = curl (Prediction.d _) v := by
  rw [Schur.physical hb ht] at hu hv
  obtain ⟨cu,pu⟩ := (Schur.equality ht hc β _ u).mp hu
  obtain ⟨cv,pv⟩ := (Schur.equality ht hc β _ v).mp hv
  have fit : (grid l M).full u = (grid l M).full v := by
    have hbo : 0 < β / l.val := by positivity
    apply (Function.LeftInverse.injective (g := Schur.inverse (β/l.val)) (f := normalized (β/l.val))
      (Schur.inverse_normalized hbo))
    funext q i
    have t := congrFun (congrFun (pu.trans pv.symm) q) i
    unfold Schur.residual at t
    have s := congrArg (fun w : ℂ => w * (τ:ℂ)) t
    simp only [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')] at s
    linear_combination -s
  obtain ⟨ψ,e⟩ := Schur.is_gradient hc hb (cu.trans cv.symm) fit
  rw [e,TreeQuotient.gauge]

lemma identifies (hb : 0 < β) (ht : 0 < τ) (hc : Schur.Positive C) (pen : k.penalty = τ⁻¹)
    (q : Compares (bigger P.L h) β C H) (t : Inputs (stepData P k n) A H G)
    (hs : Hᵀ = H) {a : Angle M} (ha : Schur.RealField a) {u : Angle (fine P.L M)}
    (hu : Schur.block β τ C a u = Schur.value (β/P.L.val) (Schur.step P.L M τ C) a) :
    curl (Prediction.d _) u = curl (Prediction.d _) (down (bigger P.L h) (A *ᵥ up h a)) := by
  obtain ⟨v,cv,e⟩ := project_attains hb ht hc pen q t hs ha
  exact (same_curl hb ht hc hu e).trans cv

end YMCS.Descent
