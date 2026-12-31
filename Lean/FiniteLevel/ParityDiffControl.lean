import ParityBlochReduction
/-!
# Uniform bounds on scaled forward differences

The family index can include the mesh, transfer frequency and fermion
frequency. Constants may depend on the nonnegative offset and the
derivative order. They are uniform in the family index.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace YMCS.Curvature.Block.Wilson.Differences
variable {ι : Type} {T : ι → ℝ} {f g : ι → ℕ → ℝ} {d : ℕ}

def Bounded (f : ι → ℕ → ℝ) : Prop := ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i n| ≤ C

def step (T : ι → ℝ) (f : ι → ℕ → ℝ) (i : ι) (n : ℕ) :=
  T i * (f i (n+1) - f i n)

def shift (f : ι → ℕ → ℝ) (i : ι) (n : ℕ) := f i (n+1)

def Control (T : ι → ℝ) : ℕ → (ι → ℕ → ℝ) → Prop
  | 0, f => Bounded f
  | d+1, f => Bounded f ∧ Control T d (step T f)

lemma Bounded.add (a : Bounded f) (b : Bounded g) : Bounded (fun i n => f i n + g i n) := by
  intro n
  obtain ⟨A,u,h⟩ := a n
  obtain ⟨B,v,k⟩ := b n
  exact ⟨A+B,add_nonneg u v,fun i => (abs_add_le _ _).trans (add_le_add (h i) (k i))⟩

lemma Bounded.neg (a : Bounded f) : Bounded (fun i n => -f i n) := by
  simpa only [Bounded,abs_neg] using a

lemma Bounded.mul (a : Bounded f) (b : Bounded g) : Bounded (fun i n => f i n * g i n) := by
  intro n
  obtain ⟨A,u,h⟩ := a n
  obtain ⟨B,v,k⟩ := b n
  refine ⟨A*B,mul_nonneg u v,fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h i) (k i) (abs_nonneg _) u

lemma Bounded.shifted (a : Bounded f) : Bounded (shift f) := fun n => a (n+1)

lemma Control.bound (a : Control T d f) : Bounded f := by
  cases d with
  | zero => exact a
  | succ => exact a.1

lemma Control.drop (a : Control T (d+1) f) : Control T d f := by
  induction d generalizing f with
  | zero => exact a.1
  | succ _ ih => exact ⟨a.1,ih a.2⟩

lemma Control.shifted (a : Control T d f) : Control T d (shift f) := by
  induction d generalizing f with
  | zero => exact a.bound.shifted
  | succ _ ih => exact ⟨a.bound.shifted,ih a.2⟩

lemma Control.zero (T : ι → ℝ) (d : ℕ) : Control T d (fun _ _ => 0) := by
  have b : Bounded (fun (_:ι) _ => 0) := fun _ => ⟨0,le_rfl,fun _ => (abs_zero).le⟩
  induction d with
  | zero => exact b
  | succ d ih =>
    refine ⟨b,?_⟩
    unfold step
    simpa only [sub_self,mul_zero] using ih

lemma Control.fixed {a : ι → ℝ} (h : Bounded (fun i _ => a i)) :
    Control T d (fun i _ => a i) := by
  cases d with
  | zero => exact h
  | succ d =>
    refine ⟨h,?_⟩
    unfold step
    simp only [sub_self,mul_zero]
    exact Control.zero _ _

lemma Control.const (a : ℝ) : Control T d (fun _ _ => a) :=
  Control.fixed fun _ => ⟨|a|,abs_nonneg _,fun _ => le_rfl⟩

lemma Control.add (a : Control T d f) (b : Control T d g) :
    Control T d (fun i n => f i n + g i n) := by
  induction d generalizing f g with
  | zero => exact a.bound.add b.bound
  | succ d ih =>
    refine ⟨a.bound.add b.bound,?_⟩
    have e : step T (fun i n => f i n + g i n) =
        (fun i n => step T f i n + step T g i n) := by funext i n; unfold step; ring
    rw [e]
    exact ih a.2 b.2

lemma Control.neg (a : Control T d f) : Control T d (fun i n => -f i n) := by
  induction d generalizing f with
  | zero => exact a.bound.neg
  | succ d ih =>
    refine ⟨a.bound.neg,?_⟩
    have e : step T (fun i n => -f i n) =
        (fun i n => -step T f i n) := by funext i n; unfold step; ring
    rw [e]
    exact ih a.2

lemma Control.sub (a : Control T d f) (b : Control T d g) :
    Control T d (fun i n => f i n - g i n) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma Control.mul (a : Control T d f) (b : Control T d g) :
    Control T d (fun i n => f i n * g i n) := by
  induction d generalizing f g with
  | zero => exact a.bound.mul b.bound
  | succ d ih =>
    refine ⟨a.bound.mul b.bound,?_⟩
    have e : step T (fun i n => f i n * g i n) = (fun i n =>
        step T f i n * shift g i n + f i n * step T g i n) := by
      funext i n; unfold step shift; ring
    rw [e]
    exact (ih a.2 b.drop.shifted).add (ih a.drop b.2)

#print axioms Control.drop
#print axioms Control.shifted
#print axioms Control.add
#print axioms Control.mul
end YMCS.Curvature.Block.Wilson.Differences
end
