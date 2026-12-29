import ExteriorCross
import Mathlib.Analysis.Convex.Slope
/-! A dyadic square of small defects propagates to the next square.
The argument permits a cyclic heat trace on all positive real cuts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

theorem longer (w : Trace F) (a : 0 < t) (b : 0 < x) (c : 0 < y)
    {s : ℝ} (u : t ≤ s) : loss F s x y ≤ loss F t x y := by
  rcases u.eq_or_lt with rfl|u
  · exact le_rfl
  have h := w.convex b c
  have j : 2*s ∈ Set.Ioi (0:ℝ) := show 0 < 2*s by linarith
  have i : t ∈ Set.Ioi (0:ℝ) := a
  have d := h.secant_mono_aux1 i j u (show s < 2*s by linarith)
  have e := h.secant_mono_aux1 i j (show t < 2*t by linarith) (by linarith)
  unfold loss miss
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2*s-t by linarith)
  linarith only [e,d]

def control (F : Box) (t T ε : ℝ) :=
  ∀ x ∈ Set.Icc t T, ∀ y ∈ Set.Icc t T, loss F t x y ≤ ε

variable {T : ℝ}

lemma double_side (a : 0 < t) (s : 2*t ≤ T) (b : x ∈ Set.Icc t (2*T))
    (g : 0 ≤ ε) (h : ∀ x ∈ Set.Icc t T, loss F t x y ≤ ε)
    (u : ∀ x ∈ Set.Icc t T, loss F x y (2*t) ≤ ε)
    (c : 0 < y) (w : Trace F) : loss F t x y ≤ 3*ε := by
  rcases le_total x T with e|e
  · linarith [h _ ⟨b.1,e⟩]
  have d : x/2 ∈ Set.Icc t T := ⟨by linarith,by linarith [b.2]⟩
  have v := extend_x w a (a.trans_le d.1) c
  rw [mul_div_cancel₀ _ two_ne_zero] at v
  linarith [h _ d,u _ d]

theorem enlarge (w : Trace F) (a : 0 < t) (s : 2*t ≤ T) (g : 0 ≤ ε)
    (h : control F t T ε) : control F t (2*T) (9*ε) := by
  have i : 2*t ∈ Set.Icc t T := ⟨by linarith,s⟩
  have u (x : ℝ) (b : x ∈ Set.Icc t T) (y : ℝ) (c : y ∈ Set.Icc t (2*T)) :
      loss F t x y ≤ 3*ε := by
    rcases le_total y T with e|e
    · linarith [h x b y ⟨c.1,e⟩]
    have d : y/2 ∈ Set.Icc t T := ⟨by linarith,by linarith [c.2]⟩
    have v := extend_y w a (a.trans_le b.1) (a.trans_le d.1)
    rw [mul_div_cancel₀ _ two_ne_zero] at v
    have q := (longer w a (a.trans_le i.1) (a.trans_le b.1) d.1).trans (h _ i _ b)
    linarith [h x b _ d]
  intro x b y c
  rw [show 9*ε = 3*(3*ε) by ring]
  rcases le_total x T with e|e
  · linarith [u _ ⟨b.1,e⟩ y c]
  have d : x/2 ∈ Set.Icc t T := ⟨by linarith,by linarith [b.2]⟩
  have v := extend_x w a (a.trans_le d.1) (a.trans_le c.1)
  rw [mul_div_cancel₀ _ two_ne_zero] at v
  have q : loss F t y (2*t) ≤ 3*ε :=
    double_side a s c g (fun z hz => h z hz _ i)
      (fun z hz => (longer w a (a.trans_le i.1) (a.trans_le i.1) hz.1).trans
        (h _ i _ i)) (a.trans_le i.1) w
  have l := (longer w a (a.trans_le c.1) (a.trans_le i.1) d.1).trans q
  linarith [u _ d y c]

theorem propagate (w : Trace F) (a : 0 < t) (s : 2*t ≤ T) (g : 0 ≤ ε)
    (e : ε ≤ 1/18) (h : control F t T ε) :
    control F (2*t) (2*T) (324*ε^2) := by
  intro x b y c
  have f := enlarge w a s g h x ⟨by linarith [b.1],b.2⟩ y ⟨by linarith [c.1],c.2⟩
  have i : 0 < x := by linarith [b.1]
  have j : 0 < y := by linarith [c.1]
  refine (cooling w a i j (by linarith)).trans ?_
  nlinarith only [pow_le_pow_left₀ (nonneg w a i j) f 2]

end Exterior
end YMCS.Five
end
