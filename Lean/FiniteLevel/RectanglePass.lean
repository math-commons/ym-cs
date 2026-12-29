import RectangleOrder
/-!
# A checked path at order eleven sixths with two order-two endpoints
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
variable {M A U B W C Z m : ℕ}

def lastCheck (M A : ℕ) (i : Ticket) : Bool :=
  let k := i.row
  decide (A < M ∧ k.u < M ∧ k.w < M ∧ 9*(M+k.w)^2 ≤ 10*(M^2+k.w^2))
    && edge M 11 A k.u k.b i.uHigh && edge M 11 k.u k.w k.c i.wHigh

def path (M : ℕ) (last : Ticket) : ℕ → List Ticket → Bool
  | a, [] => lastCheck M a last
  | a, i::xs => accepted M a i && path M last i.row.z xs

def multiplier (xs : List Ticket) := factor 11 * span (xs.map Ticket.row)

lemma last_sound {i : Ticket} (p : 0 < M) (d : lastCheck M A i)
    (h : Trace F) (q : 0 < t) (r : Wins F t order (ratio M A)) :
    Slab.defect F t ≤ 1/10 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp d
  obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨k,f,g,y⟩ := of_decide_eq_true e
  have u := leave h q (ratio_valid p k) (ratio_valid p f) (ratio_valid p g) r
    (edge_sound p (by decide) k f c) (edge_sound p (by decide) f g b)
  have o : passes M i.row.w [] = true := decide_eq_true ⟨g,y⟩
  simpa only [span,mul_one] using (run p o h q u).2

theorem path_sound {xs : List Ticket} {last : Ticket} (p : 0 < M)
    (d : path M last A xs) (h : Trace F) (q : 0 < t) (r : Wins F t order (ratio M A)) :
    Slab.defect F (t * span (xs.map Ticket.row)) ≤ 1/10 := by
  induction xs generalizing A t with
  | nil =>
    simpa [span] using last_sound p d h q r
  | cons i xs ih =>
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp d
    obtain ⟨v,w⟩ := accepted_sound p b h q r
    rw [List.map_cons,span,← mul_assoc]
    exact ih c (mul_pos q v) w

theorem via {xs : List Ticket} {last : Ticket} (p : 0 < M) (v : U < M) (e : A < M)
    (b : x ≤ 1-powerPair 2 (ratio M U)) (y : U^12 ≤ A^11*M) (d : path M last A xs)
    (l : 0 < numer (xs.map Ticket.row)) (k : 0 < denom (xs.map Ticket.row)) :
    Test x (multiplier xs) := by
  have a := one_pos.trans (factor_bounds (by decide : 0 < 11)).1
  refine ⟨?_,?_⟩
  · rw [multiplier,span_eq]
    positivity
  intro F t h r u
  have w := enter h r (ratio_valid p v) (ratio_valid p e)
    (square_start (u.trans b)) (time_upper p (by decide) y)
  rw [multiplier,← mul_assoc]
  exact path_sound p d h (mul_pos r a) w

#print axioms last_sound
#print axioms path_sound
#print axioms via
end YMCS.Marked.FiniteLevel.Rectangle
