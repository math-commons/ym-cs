import ParityTailRoute
/-!
# All intervening Schur lifts on the level-one integration history
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Transport
namespace Linked
variable (t : Linked r X ρ initial h) (i j : Fin (h.n+1))

theorem reaches_input {n : ℕ} (T : Fields M → (t.edge j).first.Tangent)
    (e : Reaches l τ n T) (x : Fields M → t.LiftedFields)
    (d : ∀ A, t.Lifts j (T A) (x A)) (k : ℕ) (len : i.val + k = j.val) :
    Reaches l τ (n+k) (fun B => x B i) := by
  induction k generalizing i with
  | zero =>
    have s : i = j := Fin.ext len
    subst i
    rw [show (fun B => x B j) = T from funext fun B => (d B).1]
    exact e
  | succ k ih =>
    let a : Fin (h.n+1) := ⟨i.val+1, by omega⟩
    have u : i < j := Fin.lt_def.mpr (by omega)
    have g := ih a (by dsimp [a]; omega)
    have w := g.move (t.join i a rfl)
    have q : (fun B => x B i) =
        fun B => lowLift (t.edge i).w.D (Frame.pullTangent (t.join i a rfl) (x B a)) := by
      funext B
      rw [(d B).2 i u,t.exit_eq i a rfl]
    rw [q]
    exact w.advance (t.edge i)

theorem reaches_back {n : ℕ} (T : Fields M → (t.edge j).first.Tangent)
    (e : Reaches l τ n T) (d : i ≤ j) :
    Reaches l τ (n + (j.val-i.val)) (fun B => t.back i j d (T B)) := by
  choose x hx using fun A => t.lifts j (T A)
  rw [show (fun B => t.back i j d (T B)) = fun B => x B i from
    funext fun B => t.back_eq i j d _ _ (hx B)]
  exact t.reaches_input i j T e x hx _ (Nat.add_sub_of_le d)

theorem reaches_high :
    Reaches l τ j.val (t.back 0 j (Fin.zero_le j)) := by
  simpa only [id_eq,Fin.val_zero,Nat.sub_zero,zero_add] using
    t.reaches_back 0 j id first (Fin.zero_le j)

def fromLast (A : (t.edge (Fin.last h.n)).last.Tangent) :=
  t.back 0 (Fin.last h.n) (Fin.zero_le _) (lowLift (t.edge (Fin.last h.n)).w.D A)

theorem reaches_last : Reaches l τ (h.n+1) t.fromLast := by
  let a := Fin.last h.n
  have k := Reaches.advance (t.edge a) (first (M:=(t.edge a).last.grid))
  have q := t.reaches_back 0 a _ k (Fin.zero_le a)
  rw [show 0+1+(a.val-(0 : Fin (h.n+1)).val) = h.n+1 by simp [a,Nat.add_comm]] at q
  exact q

#print axioms reaches_input
#print axioms reaches_back
#print axioms reaches_high
#print axioms reaches_last
end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
