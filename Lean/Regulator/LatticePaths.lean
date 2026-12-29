import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open List
/-! Local filling of lattice words. All site additions take place on
the actual torus. Closing in the lift is imposed by balanced signed counts. -/

namespace YMCS.LatticePaths
noncomputable section
variable {X D G : Type*} [AddCommGroup X] [Group G]

structure InvariantDistance (G : Type*) [Group G] where
  d : G → G → ℝ
  zero : ∀ a, d a a = 0
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  left : ∀ a b c, d (a*b) (a*c) = d b c
  right : ∀ a b c, d (b*a) (c*a) = d b c

structure Links (X D G : Type*) [AddCommGroup X] [Group G] where
  shift : D → X
  rev : D → D
  invol : Function.Involutive rev
  distinct : ∀ i, i ≠ rev i
  opposite : ∀ i, shift (rev i) = -shift i
  U : X → D → G
  inverse : ∀ x i, U (x+shift i) (rev i) = (U x i)⁻¹

namespace Links

variable (A : Links X D G) (d : InvariantDistance G)

def endAt (x : X) (p : List D) := x + (p.map A.shift).sum

def along (x : X) : List D → G
  | [] => 1
  | i :: p => A.U x i * along (x + A.shift i) p

lemma start (x : X) (i : D) (p : List D) :
    A.endAt x (i :: p) = A.endAt (x + A.shift i) p := by
  simp [endAt,add_assoc]

lemma join (x : X) (p q : List D) :
    A.along x (p ++ q) = A.along x p * A.along (A.endAt x p) q := by
  induction p generalizing x with
  | nil => simp [along,endAt]
  | cons i p ih => rw [cons_append,along,along,A.start,ih,mul_assoc]

lemma cancel (x : X) (i : D) (p : List D) :
    A.along x (i :: A.rev i :: p) = A.along x p := by
  simp [along,A.opposite,A.inverse,← mul_assoc]

def plaquette (x : X) (i j : D) :=
  d.d (A.U x i * A.U (x + A.shift i) j) (A.U x j * A.U (x + A.shift j) i)

def localBound (x : X) (m : ℕ) (ε : ℝ) :=
  ∀ p : List D, p.length < m → ∀ i j, A.plaquette d (A.endAt x p) i j ≤ ε

lemma swap (x : X) (i j : D) (p : List D) :
    d.d (A.along x (i :: j :: p)) (A.along x (j :: i :: p)) =
    A.plaquette d x i j := by
  simp only [along, ← mul_assoc, add_right_comm x (A.shift j) (A.shift i)]
  exact d.right _ _ _

/-- Exchange one step with a block. Only faces reached along its prefixes enter. -/
theorem move (x : X) (i : D) (p q : List D) {ε : ℝ}
    (h : A.localBound d x p.length ε) :
    d.d (A.along x (i :: (p ++ q))) (A.along x (p ++ i :: q)) ≤ p.length * ε := by
  induction p generalizing x with
  | nil => simp [d.zero]
  | cons j p ih =>
    have h₀ := h [] (by simp) i j
    rw [show A.endAt x [] = x by simp [endAt]] at h₀
    have h₁ : A.localBound d (x+A.shift j) p.length ε := by
      intro w hw a b
      rw [← A.start]
      exact h _ (by simpa) a b
    refine (d.triangle _ (A.along x (j :: i :: (p ++ q))) _).trans ?_
    rw [cons_append, cons_append,A.swap,along,show A.along x (j :: (p ++ i :: q)) = _ from along.eq_2 _ _ _ _,d.left,length_cons,Nat.cast_add,
      Nat.cast_one]
    linarith only [h₀, ih _ h₁]

/-- Reverse just the first step of a square. Removing its two parallel
links by isometries exchanges the order of the directions. -/
lemma flip (x : X) (i j : D) :
    A.plaquette d x (A.rev i) j = A.plaquette d (x-A.shift i) j i := by
  let y := x-A.shift i
  have e (z : X) : A.U z (A.rev i) = (A.U (z - A.shift i) i)⁻¹ := by
    simpa using A.inverse (z-A.shift i) i
  unfold plaquette
  rw [A.opposite,e x,e (x+A.shift j),← sub_eq_add_neg,
    add_sub_right_comm x (A.shift j),sub_add_cancel,
    ← d.left (A.U y i), ← d.right (A.U (y+A.shift j) i)]
  simp only [y, ← mul_assoc,mul_inv_cancel,one_mul,inv_mul_cancel_right]

variable [DecidableEq D]

def balanced (p : List D) := ∀ i, p.count i = p.count (A.rev i)

lemma remainder (i : D) (p q : List D)
    (b : A.balanced (i :: (p ++ A.rev i :: q))) : A.balanced (p ++ q) := by
  intro j
  have e := b j
  have f : (A.rev i = A.rev j) ↔ i = j := A.invol.injective.eq_iff
  have g : (i = A.rev j) ↔ A.rev i = j := by
    rw [← A.invol.injective.eq_iff (a := i) (b := A.rev j), A.invol j]
  simp only [count_cons,count_append,beq_iff_eq,f,g] at e
  rw [count_append,count_append]
  omega

theorem fill (x : X) {ε : ℝ} (he : 0 ≤ ε) (p : List D) (b : A.balanced p)
    (h : A.localBound d x p.length ε) :
    d.d (A.along x p) 1 ≤ (p.length:ℝ)^2*ε := by
  match p with
  | [] => simp [along,d.zero]
  | i :: w =>
    have hi : A.rev i ∈ w := by
      have e := b i
      simp only [count_cons, beq_self_eq_true, if_true, beq_iff_eq, A.distinct, if_false] at e
      exact count_pos_iff.mp (by omega)
    obtain ⟨p,q,rfl⟩ := mem_iff_append.mp hi
    have hp : A.localBound d x p.length ε := fun r hr =>
      h r (by simp; omega)
    have hq : A.localBound d x (p++q).length ε := fun r hr =>
      h r (by simp at hr ⊢; omega)
    have m := A.move d x i p (A.rev i :: q) hp
    have e : A.along x (p ++ i :: A.rev i :: q) = A.along x (p ++ q) := by
      rw [A.join,A.cancel,← A.join]
    rw [e] at m
    have ih := fill x he (p ++ q) (A.remainder i _ _ b) hq
    refine (d.triangle _ (A.along x (p++q)) _).trans ((add_le_add m ih).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ he
    simp only [length_cons,length_append,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) p.length,Nat.cast_nonneg (α:=ℝ) q.length]
termination_by p.length
decreasing_by subst w; simp; omega

def backward (p : List D) := p.reverse.map A.rev

omit [DecidableEq D] in
lemma reverse_along (x : X) (p : List D) :
    A.along (A.endAt x p) (A.backward p) = (A.along x p)⁻¹ ∧
    A.endAt (A.endAt x p) (A.backward p) = x := by
  induction p generalizing x with
  | nil => simp [endAt,along,backward]
  | cons i p ih =>
    have e : A.backward (i::p) = A.backward p ++ [A.rev i] := by simp [backward]
    have f (u : X) (w t : List D) :
        A.endAt u (w ++ t) = A.endAt (A.endAt u w) t := by simp [endAt,add_assoc]
    obtain ⟨h₁,h₂⟩ := ih (x+A.shift i)
    rw [e,A.start,A.join,h₁,h₂,f,h₂]
    simp [along,A.inverse,endAt,A.opposite]

theorem across (x : X) (p q : List D) {ε : ℝ} (he : 0 ≤ ε)
    (same : A.endAt x p = A.endAt x q) (closed : A.balanced (p ++ A.backward q))
    (h : A.localBound d x (p.length + q.length) ε) :
    d.d (A.along x p) (A.along x q) ≤ ((p.length:ℝ) + q.length)^2 * ε := by
  have hl : (p ++ A.backward q).length = p.length + q.length := by simp [backward]
  have e := A.fill d x he _ closed (by rwa [hl])
  rw [hl, Nat.cast_add, A.join,same,(A.reverse_along x q).1] at e
  rw [← d.right ((A.along x q)⁻¹), mul_inv_cancel]
  exact e

end Links

end
end YMCS.LatticePaths
