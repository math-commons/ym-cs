import LoopTimeSecant
/-!
# Uniform padding for histories at fixed positive delay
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

open scoped NNReal
open History

def ticks (G : Grid I) (j : I) (t : ℝ) := (G.round j t).toNat

lemma Grows.positive (d : G.Grows f) (a : G.At f z t) (b : 0 < t) :
    ∀ᶠ j in f, 0 < z j := by
  filter_upwards [d.pos,Tendsto.eventually_const_lt b a] with j e q
  change 0 < G.mesh j * (z j:ℝ) at q
  exact_mod_cast pos_of_mul_pos_right q e.le

lemma Grows.tick (d : G.Grows f) (b : 0 < t) :
    G.At f (fun j => (G.ticks j t:ℤ)) t := by
  have q := d.rounded (fun _ => t) tendsto_const_nhds
  apply Tendsto.congr' _ q
  filter_upwards [d.positive q b] with j e
  simp only [ticks,Int.toNat_of_nonneg e.le]

lemma Grows.first (d : G.Grows f) (b : 0 < t) :
    ∀ᶠ j in f, 1 ≤ G.ticks j t ∧ 4*(G.ticks j t:ℤ) < ((G.box j 2).val:ℤ) := by
  have q := d.tick b
  have r := (q.add q).add (q.add q)
  filter_upwards [d.pos,d.positive q b,
    Tendsto.eventually_lt_const (lt_add_one (t+t+(t+t))) r,
    d.long.eventually (eventually_gt_atTop (t+t+(t+t)+1))] with j h u v z
  have y := v.trans z
  have p := (mul_lt_mul_iff_right₀ h).mp y
  have e : (G.ticks j t:ℤ) + G.ticks j t + ((G.ticks j t:ℤ)+G.ticks j t) <
      ((G.box j 2).val:ℤ) := by exact_mod_cast p
  exact ⟨by omega,by omega⟩

lemma tick_le (G : Grid I) {s : ℝ} (b : t ≤ s) {j : I} (p : 0 < G.mesh j) :
    G.ticks j t ≤ G.ticks j s :=
  Int.toNat_le_toNat (Int.floor_mono (div_le_div_of_nonneg_right b p.le))

lemma Grows.padding (d : G.Grows f) (b : 0 < t) (h : ∀ x ∈ w, t+t < x.1) :
    ∀ᶠ j in f, Room (G.box j) (retime (G.symClock j) w) ((G.ticks j t:ℤ)+G.ticks j t) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ _ _ _ g => by cases g
  | cons x w ih =>
    have q := d.odd_at x.1
    have r := (d.tick b).add (d.tick b)
    have e := (q.add r).add (q.add r)
    let y := x.1 + (t+t) + (x.1+(t+t))
    filter_upwards [ih (fun u g => h _ (List.mem_cons_of_mem x g)), d.pos,
      d.positive (q.sub r) (sub_pos.mpr (h _ List.mem_cons_self)),
      Tendsto.eventually_lt_const (lt_add_one y) e,
      d.long.eventually (eventually_gt_atTop (y+1))] with j a s u v z k hk p m
    rcases List.mem_cons.mp m with rfl|i
    · have g := (mul_lt_mul_iff_right₀ s).mp (v.trans z)
      let m := G.ticks j t
      let n := G.symClock j x.1
      have l : n + (m+m:ℤ) + (n+(m+m:ℤ)) < ((G.box j 2).val:ℤ) := by
        exact_mod_cast g
      change 0 < n - (m+m:ℤ) at u
      change |k| ≤ (m+m:ℤ) at hk
      rw [abs_le] at hk
      change 0 ≤ n+k ∧ n+k+(n+k) < ((G.box j 2).val:ℤ)
      omega
    exact a k hk _ i

def waiting (G : Grid I) (s : ℝ≥0) (x : History) (j : I) :=
  retime (G.symClock j) (later s x).word

lemma Grows.buffered (d : G.Grows f) {s : ℝ≥0} (b : 0 < t) (c : t+t < s) (x : History) :
    ∀ᶠ j in f, Buffer (G.box j) (G.waiting s x j) (G.ticks j t) := by
  have u : ∀ y ∈ (later s x).word, t+t < y.1 := by
    intro y hy
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hy
    exact c.trans_le (le_add_of_nonneg_left (x.forward p m))
  filter_upwards [d.first b,d.padding b u] with j h g
  exact ⟨h.1,h.2,g⟩

end Grid

#print axioms Grid.Grows.positive
#print axioms Grid.Grows.tick
#print axioms Grid.Grows.first
#print axioms Grid.tick_le
#print axioms Grid.Grows.padding
#print axioms Grid.Grows.buffered

end YMCS.Torus.WilsonLoop.Time
