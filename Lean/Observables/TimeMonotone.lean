import TimeSecant

/-!
# Complete monotonicity of signed time differences at finite spacing
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

def Positive (F : ℕ → ℝ) :=
  ∃ X c : ℕ → ℝ, (∀ i, 0 ≤ X i) ∧ (∀ i, X i ≤ 1) ∧ (∀ i, 0 ≤ c i) ∧
    ∀ m, 2 ≤ m → HasSum (fun i => c i * X i^m) (F m)

lemma Positive.next (h : Positive F) (p : 0 < a) : Positive (down a F) := by
  obtain ⟨X,c,q,s,w,e⟩ := h
  refine ⟨X,fun i => (c i*(1-X i))/a,q,s,fun i =>
    div_nonneg (mul_nonneg (w i) (sub_nonneg.mpr (s i))) p.le,fun m u => ?_⟩
  have z := ((e m u).sub (e (m+1) (by omega))).div_const a
  refine z.congr_fun fun i => ?_
  simp only [pow_succ]
  ring

lemma Positive.dec (h : Positive F) (m : ℕ) (i : 2 ≤ m) : F (m+1) ≤ F m := by
  obtain ⟨X,c,q,s,w,e⟩ := h
  exact hasSum_le (fun j => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (q j) (s j) (Nat.le_succ _)) (w j))
      (e (m+1) (by omega)) (e m i)

lemma Positive.convex (h : Positive F) : Rising F := by
  intro m i
  have z := (h.next one_pos).dec m i
  simp only [down,div_one] at z
  unfold rise
  linarith

def anchor (F : ℕ → ℝ) (n m : ℕ) := F m - m*(F n / n)

theorem normalized (h : TwoStep F X) (i : 2 ≤ n) :
    Positive (fun m => exp (anchor F n m)) := by
  have z := h.shift (F n/n)
  have u : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have r := z.2.2 n i
  simp only [mul_div_cancel₀ _ u,sub_self,exp_zero] at r
  refine ⟨_,fun _ => 1,z.1,?_,fun _ => zero_le_one,?_⟩
  · intro j
    apply (pow_le_pow_iff_left₀ (z.1 j) zero_le_one (by omega : n ≠ 0)).mp
    rw [one_pow]
    exact le_hasSum r j fun k _ => pow_nonneg (z.1 k) n
  intro m p
  simpa only [one_mul,anchor] using z.2.2 m p

#print axioms Positive.next
#print axioms Positive.dec
#print axioms Positive.convex
#print axioms normalized

end YMCS.Marked.Stress.Time
