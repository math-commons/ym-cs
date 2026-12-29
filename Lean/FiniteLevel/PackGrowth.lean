import PackGate
/-!
# A polynomial factor times a fixed exponential
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

def pad (r : ℕ) : ℝ := (r:ℝ)+2

lemma pad_two (r : ℕ) : 2 ≤ pad r := by unfold pad; simp
lemma pad_one (r : ℕ) : 1 ≤ pad r := by linarith [pad_two r]
lemma pad_pos (r : ℕ) : 0 < pad r := one_pos.trans_le (pad_one r)

def Growth (B : ℝ) (f : ℕ → ℝ) :=
  ∃ d : ℕ, ∀ r, 0 ≤ f r ∧ f r ≤ (pad r)^d * B^r

variable {A : ℝ} {f g : ℕ → ℝ}

lemma Growth.nn (h : Growth B f) (r : ℕ) : 0 ≤ f r := (h.choose_spec r).1

lemma Growth.smaller (h : Growth B f) (b : ∀ r, 0 ≤ g r) (c : ∀ r, g r ≤ f r) :
    Growth B g := ⟨_,fun r => ⟨b r,(c r).trans (h.choose_spec r).2⟩⟩

lemma Growth.raise (h : Growth A f) (a : 0 ≤ A) (b : A ≤ B) : Growth B f := by
  refine ⟨h.choose,fun r => ⟨h.nn r,(h.choose_spec r).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b _) (pow_nonneg (pad_pos _).le _)

lemma Growth.add (h : Growth B f) (k : Growth B g) : Growth B (fun r => f r + g r) := by
  obtain ⟨m,v⟩ := h
  obtain ⟨n,w⟩ := k
  refine ⟨m+n+1,fun r => ⟨add_nonneg (v r).1 (w r).1,?_⟩⟩
  have p := pad_pos r
  have b : 0 ≤ B^r := nonneg_of_mul_nonneg_right ((v r).1.trans (v r).2) (pow_pos p m)
  have x := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (pad_one r)
    (Nat.le_add_right m n)) b
  have y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (pad_one r)
    (Nat.le_add_left n m)) b
  have z := mul_le_mul_of_nonneg_left (pad_two r)
    (mul_nonneg (pow_nonneg p.le (m+n)) b)
  rw [pow_succ]
  linarith only [x,y,z,(v r).2,(w r).2]

lemma Growth.mul (h : Growth A f) (k : Growth B g) :
    Growth (A*B) (fun r => f r * g r) := by
  obtain ⟨m,v⟩ := h
  obtain ⟨n,w⟩ := k
  refine ⟨m+n,fun r => ⟨mul_nonneg (v r).1 (w r).1,?_⟩⟩
  rw [pow_add,mul_pow,mul_mul_mul_comm]
  exact mul_le_mul (v r).2 (w r).2 (w r).1 ((v r).1.trans (v r).2)

lemma Growth.left (h : Growth 1 f) (k : Growth B g) :
    Growth B (fun r => f r * g r) := by simpa only [one_mul] using h.mul k

lemma Growth.right (h : Growth B f) (k : Growth 1 g) :
    Growth B (fun r => f r * g r) := by simpa only [mul_one] using h.mul k

lemma constant (a : 0 ≤ x) : Growth 1 (fun _ => x) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
  exact ⟨n,fun r => ⟨a,by rw [one_pow,mul_one]; exact h.le.trans (pow_le_pow_left₀ (by norm_num) (pad_two r) _)⟩⟩

lemma padding : Growth 1 pad := ⟨1,fun r => ⟨(pad_pos r).le,by simp⟩⟩

lemma degree_poly : Growth 1 degree :=
  padding.smaller (fun r => zero_le_one.trans (degree_one r))
    (fun r => by unfold pad degree;linarith)

#print axioms Growth.nn
#print axioms Growth.smaller
#print axioms Growth.raise
#print axioms Growth.add
#print axioms Growth.mul
#print axioms Growth.left
#print axioms Growth.right
#print axioms constant
#print axioms padding
#print axioms degree_poly
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
