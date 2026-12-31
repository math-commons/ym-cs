import ParityDiffControl
/-!
# Reciprocal bounds when the stencil can hit a zero

A zero is allowed at offsets where the difference scale is bounded.
The argument uses the total inverse convention of the Maxwell kernel.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace YMCS.Curvature.Block.Wilson.Differences
variable {ι : Type} {T : ι → ℝ} {f g : ι → ℕ → ℝ} {d : ℕ}

lemma Control.inv_nonzero (a : Control T d f) (b : Bounded (fun i n => (f i n)⁻¹))
    (h : ∀ i n, f i n ≠ 0) : Control T d (fun i n => (f i n)⁻¹) := by
  induction d with
  | zero => exact b
  | succ d ih =>
    have v := ih a.drop
    refine ⟨b,?_⟩
    have e : step T (fun i n => (f i n)⁻¹) =
        (fun i n => -(step T f i n * (f i (n+1))⁻¹ * (f i n)⁻¹)) := by
      funext i n
      unfold step
      field_simp [h]
      ring
    rw [e]
    exact ((Control.mul a.2 v.shifted).mul v).neg

def Local (T : ι → ℝ) (f : ι → ℕ → ℝ) : Prop :=
  ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i n ≠ 0 → |T i| ≤ C

lemma Local.next (a : Local T f) : Local T (step T f) := by
  intro n
  obtain ⟨A,u,h⟩ := a n
  obtain ⟨B,_,k⟩ := a (n+1)
  refine ⟨max A B,u.trans (le_max_left ..),fun i e => ?_⟩
  by_cases p : f i n = 0
  · apply le_max_of_le_right
    apply k
    intro q
    exact e (by simp [step,p,q])
  exact le_max_of_le_left (h i p)

lemma Local.scaled (a : Local T f) (b : Bounded f) : Bounded (step T f) := by
  intro n
  obtain ⟨A,u,h⟩ := a.next n
  obtain ⟨B,v,k⟩ := (b.shifted.add b.neg) n
  refine ⟨A*B,mul_nonneg u v,fun i => ?_⟩
  by_cases p : step T f i n = 0
  · rw [p,abs_zero]
    exact mul_nonneg u v
  rw [step,abs_mul,sub_eq_add_neg]
  exact mul_le_mul (h i p) (k i) (abs_nonneg _) u

lemma Local.control (a : Local T f) (b : Bounded f) : Control T d f := by
  induction d generalizing f with
  | zero => exact b
  | succ _ ih => exact ⟨b,ih a.next (a.scaled b)⟩

theorem Control.inv (a : Control T d f) (b : Bounded (fun i n => (f i n)⁻¹))
    (h : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i n = 0 → |T i| ≤ C) :
    Control T d (fun i n => (f i n)⁻¹) := by
  let z := fun i n => if f i n = 0 then (1:ℝ) else 0
  have loc : Local T z := by
    intro n
    obtain ⟨C,u,e⟩ := h n
    exact ⟨C,u,fun i m => e i (by by_contra k; exact m (if_neg k))⟩
  have v : Bounded z := by
    intro n
    exact ⟨1,zero_le_one,fun i => by unfold z; split <;> simp⟩
  have w : Control T d z := loc.control v
  have j : ∀ i n, f i n + z i n ≠ 0 := by
    intro i n
    unfold z
    split <;> simp_all
  have e : (fun i n => (f i n + z i n)⁻¹) = fun i n => (f i n)⁻¹ + z i n := by
    funext i n
    unfold z
    split <;> simp_all
  have g := (a.add w).inv_nonzero (by rw [e]; exact b.add v) j
  rw [e] at g
  simpa only [add_sub_cancel_right] using g.sub w

#print axioms Control.inv_nonzero
#print axioms Local.control
#print axioms Control.inv
end YMCS.Curvature.Block.Wilson.Differences
end
