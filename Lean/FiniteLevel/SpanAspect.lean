import SpanScore
/-!
# An explicit aspect for controlling every line in the larger spatial square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}
open Arc FiveBox FiveBox.CapSignal

def depth (r L : ℕ) :=
  ⌈256*(degree r)^2 + degree r * freeze r (bill L (budget r L))⌉₊ + 1

def threshold (r : ℕ) := depth r (Corner.aspect r)

lemma depth_pos (r L : ℕ) : 0 < depth r L := Nat.succ_pos _

lemma enough (a : depth r L ≤ n) :
    aspect n / 4 ≤ span (radius r)/8 ∧
      degree r * freeze r (bill L (budget r L)) * (aspect n / 4) ≤ 1/4 := by
  have v : 256*(degree r)^2 + degree r * freeze r (bill L (budget r L)) ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans a))
  have h : 0 < degree r := one_pos.trans_le (degree_one r)
  have p := mul_nonneg h.le (freeze_nn (bill_nn L (budget_nn r L)) r)
  constructor
  · unfold aspect Arc.span radius
    field_simp
    linarith
  unfold aspect
  field_simp
  linarith [sq_nonneg (degree r)]

def Endpoint (L : ℕ) (x : ℝ) := x = 1 ∨ x = (L:ℝ)

lemma Endpoint.interval (i : 0 < L) (u : Endpoint L x) :
    x ∈ Set.Icc 1 (2*degree L) := by
  have v : (1:ℝ) ≤ L := by exact_mod_cast i
  unfold degree
  rcases u with rfl|rfl <;> constructor <;> linarith

theorem line_mass (a : Arc.Short F r (aspect n/4)) (p : r ≤ L) (q : 0 < L)
    (l : depth r L ≤ n) (i : Endpoint L x) (j : Endpoint L y)
    (h : HeatList (fun t => F t x y) X) :
    mass (Exterior.thermal X 1) ≤ r + 1/64 := by
  obtain ⟨u,v⟩ := enough l
  exact read_mass h (little a p u v (i.interval q) (j.interval q))

#print axioms depth_pos
#print axioms enough
#print axioms line_mass
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
