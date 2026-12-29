import RectangleEleven
/-!
# Entering and leaving the intermediate order on the same physical cube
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

lemma enter (h : Trace F) (q : 0 < t) (v : Valid x) (e : Valid y)
    (d : Wins F t 2 x) (l : x^(factor 11) ≤ y) :
    Wins F (t * factor 11) order y := by
  have a : 0 < t*2 := by positivity
  have b : 1 < factor 11 := (factor_bounds (by decide)).1
  unfold Wins Meets
  rw [mul_assoc,show factor 11 * order = 2 by norm_num [factor,order]]
  exact (power_antitone e (v.power (one_pos.trans b)).1 l ord).trans
    (cool (h.lists a a).choose_spec q v b (factor_bounds (by decide)).2 ord
      (by norm_num [factor,order]) d)

lemma leave (h : Trace F) (q : 0 < t) (m : Valid v) (l : Valid u) (i : Valid w)
    (d : Wins F t order v) (g : powerPair order u ≤ powerPair (order*factor 11) v)
    (f : powerPair order w ≤ powerPair (order*factor 11) u) :
    Wins F t 2 w := by
  have a : 0 < t*2 := by positivity
  have r := widen h q ord (factor_bounds (by decide : 0 < 11)).1.le m l d g f
  rw [show order * factor 11 = 2 by norm_num [order,factor]] at r
  exact dilate (h.lists a a).choose_spec q i ord (by norm_num [order]) r

structure Ticket where
  row : Row
  uHigh : ℕ
  wHigh : ℕ

def accepted (M A : ℕ) (i : Ticket) : Bool :=
  let k := i.row
  let n := k.steps
  decide (2 ≤ n ∧ A < M ∧ k.u < M ∧ k.w < M ∧ k.z < M ∧ k.w^(n+1) ≤ k.z^n*M)
    && edge M n A k.u k.b i.uHigh && edge M n k.u k.w k.c i.wHigh

theorem accepted_sound {i : Ticket} (p : 0 < M) (d : accepted M A i)
    (h : Trace F) (q : 0 < t) (r : Wins F t order (ratio M A)) :
    0 < factor i.row.steps ∧ Wins F (t * factor i.row.steps) order (ratio M i.row.z) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp d
  obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨j,k,f,g,l,y⟩ := of_decide_eq_true e
  have m : 0 < i.row.steps := by omega
  have o := (factor_bounds m).1
  have s : factor i.row.steps ≤ order := by
    have x : 2 ≤ (i.row.steps:ℝ) := by exact_mod_cast j
    rw [factor,order,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨one_pos.trans o,stride h q ord o s (ratio_valid p k) (ratio_valid p f)
    (ratio_valid p g) r (edge_sound p m k f c) (edge_sound p m f g b)
    (ratio_valid p l) (time_upper p m y)⟩

#print axioms enter
#print axioms leave
#print axioms accepted_sound
end YMCS.Marked.FiniteLevel.Rectangle
