import RepeatInitial
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

variable {a : Double M N} {μ : ℝ}

lemma Double.finer (a : Double M N) (l : ℕ+) : Double (fine l M) (fine l N) := by
  intro i
  change l.val*(N i).val = if i = 0 then 2*(l.val*(M i).val) else l.val*(M i).val
  rw [a i]
  split <;> ring

lemma finer_height (h : Tall m M) (l : ℕ+) : Tall (l.val*m) (fine l M) :=
  fun i => Nat.mul_le_mul_left l.val (h i)

def Both (l : ℕ+) (C μ ε : ℝ) (m : ℕ) (a : Double M N) (X : Laws M) (W : Laws N) :=
  FoldHistory l 2 C μ m X.e W.e (Circle a ε) ∧
  FoldHistory l 2 C μ m X.p W.p (Circle a ε)

theorem start (a : Double M N) (l : ℕ+) (k : ℤ) (β : ℝ)
    (h : Tall m M) (e₁ : 4 ≤ m) (hε : Squares.linkPrice * ε ≤ width)
    (p : bill k ≤ C) (q : μ ≤ decayRate) :
    Both l C μ ε m a (Laws.start M β k) (Laws.start N β k) := by
  have nn := (bill_nn k).trans p
  have v := count_pos M
  constructor
  · apply FoldHistory.start
    intro U V d₀
    change |log (gauge β U) - log (gauge β V) / 2| ≤ _
    rw [(initial d₀ h e₁ hε k β).1,abs_zero]
    positivity
  · apply FoldHistory.start
    intro U V d₀
    refine (initial d₀ h e₁ hε k β).2.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right p v.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg q) (Nat.cast_nonneg _)))
      (exp_pos _).le (mul_nonneg nn v.le)

/-- Only comparisons at actual *non-bare* integrations are requested.
The inherited costs and the initial determinant are not part of the input. -/
inductive Steps (l : ℕ+) (C μ ε : ℝ) (k : ℤ) :
    ℕ → ℕ → {M N : Shape} → Double M N → Laws M → Laws N → Prop where
  | bare (m : ℕ) {M N : Shape} (a : Double M N) (β : ℝ) :
      Steps l C μ ε k m 0 a (Laws.start M β k) (Laws.start N β k)
  | next {m n : ℕ} {M N : Shape} {a : Double M N} {s : ℝ}
      {I : Laws (fine l M)} {J : Laws (fine l N)}
      (prev : Steps l C μ ε k (l.val*m) n (a.finer l) I J)
      (P : Cut l M) (Q : Cut l N) (hs : 0 ≤ s)
      (empty : ∀ U V, Circle a ε U V →
        Nonempty (PositiveStep I.e J.e (Circle (a.finer l) ε) 2
          ((I.out P hs).e U) ((J.out Q hs).e V) (C*count M*exp (-μ*m))))
      (pair : ∀ U V, Circle a ε U V →
        Nonempty (PositiveStep I.p J.p (Circle (a.finer l) ε) 2
          ((I.out P hs).p U) ((J.out Q hs).p V) (C*count M*exp (-μ*m)))) :
      Steps l C μ ε k m (n+1) a (I.out P hs) (J.out Q hs)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
