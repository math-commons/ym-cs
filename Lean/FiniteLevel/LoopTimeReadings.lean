import LoopTimeSmear
/-!
# A common observable limit for signed and cutoff time schedules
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

open MomentCap
variable {α : Type} [MeasurableSpace α] {X : α → Tape ℝ} {m : ℕ}

structure Readings (f : Filter I) (S : Data) where
  readAt : I → Data
  smears : ∀ {α : Type} [MeasurableSpace α] {X : α → Tape ℝ},
    ScheduleMeasurable X → Smears f (fun j x => readAt j (X x)) (fun x => S (X x))

lemma Readings.converges (R : Readings f S) (w : Tape ℝ) :
    Tendsto (fun j => R.readAt j w) f (𝓝 (S w)) :=
  (R.smears (schedule_const (α:=ℝ) w)).pointwise 0

def HasLimit.readings (a : G.HasLimit f l S) : Readings f S where
  readAt j w := G.thermal l w j
  smears h := a.thermal_smears h

def HasLimit.clockReadings (a : G.HasLimit f l S) (p : I → ℝ → ℤ)
    (h : ∀ j, Measurable (p j)) (k : ∀ t, G.At f (fun j => p j t) t) :
    Readings f S where
  readAt j w := G.sample l p w j
  smears e := a.sample_smears e h fun _ v _ => k v.1

def capReading (G : Grid I) (l m : ℕ) (j : I) (w : Tape ℝ) :=
  regular (G.beta j) l (radiusAt m (G.beta j))
    (read (G.loops j) (retime (G.round j) w))

lemma cap_bound {j : I} (c : Layer.Control (G.box j) (G.beta j) (l:ℤ) m m)
    (w : Tape ℝ) : ‖G.capReading l m j w - G.thermal l w j‖ ≤ charge m (G.beta j) :=
  c.estimate _

lemma HasLimit.cap_limit (a : G.HasLimit f l S) (b : Tendsto G.beta f atTop)
    (c : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) (w : Tape ℝ) :
    Tendsto (fun j => G.capReading l m j w) f (𝓝 (S w)) := by
  have p : Tendsto (fun j => G.capReading l m j w - G.thermal l w j) f (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (c.mono fun _ d => cap_bound d w) ((charge_small m).comp b)
  simpa only [zero_add,sub_add_cancel] using p.add (a.all w)

def HasLimit.cutoffReadings (a : G.HasLimit f l S) (b : Tendsto G.beta f atTop)
    (c : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    Readings f S where
  readAt := G.capReading l m
  smears := by
    intro α _ X h
    refine ⟨fun j => h.readout (G.round_measurable j) (fun w =>
      regular (G.beta j) l (radiusAt m (G.beta j)) (read (G.loops j) w)),
      ⟨2,?_⟩,fun _ => a.cap_limit b c _⟩
    filter_upwards [c,((charge_small m).comp b).eventually (gt_mem_nhds zero_lt_one)]
      with j d p x
    exact (regular_le d _).trans ((add_le_add_right (show charge m (G.beta j) ≤ 1 from p.le) 1)
      |>.trans_eq (by norm_num))

end Grid

#print axioms Grid.Readings.converges
#print axioms Grid.HasLimit.readings
#print axioms Grid.HasLimit.clockReadings
#print axioms Grid.cap_bound
#print axioms Grid.HasLimit.cap_limit
#print axioms Grid.HasLimit.cutoffReadings

end YMCS.Torus.WilsonLoop.Time
