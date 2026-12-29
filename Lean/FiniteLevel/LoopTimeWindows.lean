import LoopTimeLate
/-!
# Admissible finite windows and the converse to the receding test
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

lemma At.period_lt (d : G.Grows f) (a : G.At f z t) :
    ∀ᶠ j in f, z j < ((G.box j 2).val:ℤ) := by
  filter_upwards [d.pos,Tendsto.eventually_lt_const (lt_add_one t) a,
    d.long.eventually (eventually_gt_atTop (t+1))] with j p u v
  exact_mod_cast (mul_lt_mul_iff_right₀ p).mp (u.trans v)

lemma Grows.window (d : G.Grows f) (a : G.At f z 1) (n : ℕ) (u : ∀ x ∈ w, 0 ≤ x.1) :
    ∀ᶠ j in f, Window (G.box j) (retime (G.symClock j) w) (z j) n := by
  induction w with
  | nil =>
    filter_upwards [d.positive a zero_lt_one] with j h
    exact ⟨h.le,fun _ g => by cases g⟩
  | cons x w ih =>
    have e := d.odd_at x.1
    have h := ((e.add e).add (a.scale (n+2))).period_lt d
    filter_upwards [ih (fun y g => u _ (List.mem_cons_of_mem x g)),h,d.front u] with j r k m
    refine ⟨r.1,fun y g => ?_⟩
    rcases List.mem_cons.mp g with rfl|v
    · refine ⟨(m _ List.mem_cons_self).1,?_⟩
      simpa only [Nat.cast_add,Nat.cast_ofNat] using k
    exact r.2 _ v

lemma Grows.openAt (d : G.Grows f) (a : G.At f z 1) (v : TestWord) (n : ℕ) :
    ∀ᶠ j in f, G.OpenAt z v n j := d.window a n (witness v).forward

theorem HasLimit.late [f.NeBot] (a : G.HasLimit f l S) (h : G.At f z 1) {μ : ℝ} :
    G.Late f l z μ ↔ Decay S μ := by
  constructor
  · intro d v
    obtain ⟨C,k⟩ := a.decay h d v
    exact ⟨C,(Eventually.of_forall k).frequently⟩
  intro d v
  obtain ⟨C,k⟩ := d v
  refine ⟨C+1,fun m => ?_⟩
  obtain ⟨n,u,b⟩ := (k.and_eventually (eventually_ge_atTop m)).exists
  have p : bendAt S v n < (C+1) * Real.exp (-μ)^n :=
    lt_of_le_of_lt u (mul_lt_mul_of_pos_right (lt_add_one C) (by positivity))
  apply Eventually.frequently
  filter_upwards [a.grows.openAt h v n,(a.bent h v n).eventually_lt_const p] with j w e
  exact ⟨n,b,w,e.le⟩

end Grid

#print axioms Grid.At.period_lt
#print axioms Grid.Grows.window
#print axioms Grid.Grows.openAt
#print axioms Grid.HasLimit.late

end YMCS.Torus.WilsonLoop.Time
