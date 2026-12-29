import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A face operator for the actual prediction paths

Positions are in an arbitrary abelian group, so the same identities hold in
a lift or directly modulo the periods. A backward traverse uses the negative
of the forward integral. The face operator acts on arbitrary face inputs.
-/

namespace YMCS.Detour
noncomputable section

variable {X E : Type*} [AddCommGroup X] [NormedAddCommGroup E]

def path (f : X → X → E) (x : X) : List X → E
  | [] => 0
  | v :: p => f x v + path f (x+v) p

def curl (f : X → X → E) (x u v : X) : E :=
  f x u + f (x+u) v - f (x+v) u - f x v

def strip (F : X → X → X → E) (x u : X) : List X → E
  | [] => 0
  | v :: q => F x u v + strip F (x+v) u q

def sheet (F : X → X → X → E) (x : X) (q : List X) : List X → E
  | [] => 0
  | u :: p => strip F x u q + sheet F (x+u) q p

theorem boundary (f : X → X → E) (x u : X) (q : List X) :
    strip (curl f) x u q = f x u + path f (x+u) q - f (x+q.sum) u - path f x q := by
  induction q generalizing x with
  | nil => simp [strip, path]
  | cons v q ih =>
    rw [strip, ih, curl, path, path, List.sum_cons, add_right_comm x u v, add_assoc x v]
    abel

theorem prediction (f : X → X → E) (x : X) (p q : List X) :
    path f x p + path f (x+p.sum) q - path f (x+q.sum) p - path f x q =
      sheet (curl f) x q p := by
  induction p generalizing x with
  | nil => simp [path, sheet]
  | cons u p ih =>
    rw [sheet, boundary, ← ih, path, path, List.sum_cons,
      add_right_comm x q.sum u, add_assoc x u p.sum]
    abel

theorem strip_le {F : X → X → X → E} {K : ℝ} (x u : X) (q : List X)
    (h : ∀ y, ∀ v ∈ q, ‖F y u v‖ ≤ K) :
    ‖strip F x u q‖ ≤ q.length*K := by
  induction q generalizing x with
  | nil => simp [strip]
  | cons v q ih =>
    rw [strip,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ K]
    exact (norm_add_le _ _).trans (add_le_add (h x v (.head _))
      (ih _ fun y w hw => h y w (.tail _ hw)))

theorem sheet_le {F : X → X → X → E} {K : ℝ} (x : X) (p q : List X)
    (h : ∀ y, ∀ u ∈ p, ∀ v ∈ q, ‖F y u v‖ ≤ K) :
    ‖sheet F x q p‖ ≤ p.length*(q.length*K) := by
  induction p generalizing x with
  | nil => simp [sheet]
  | cons u p ih =>
    rw [sheet,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (q.length*K)]
    exact (norm_add_le _ _).trans (add_le_add (strip_le x u q fun y => h y u (.head _))
      (ih _ fun y w hw => h y w (.tail _ hw)))

end
end YMCS.Detour
