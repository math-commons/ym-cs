import LoopTimeCoercive
/-!
# Measurable time schedules, including joint motion of coincident packets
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

local instance : MeasurableSpace (Tape ℤ) := ⊤
local instance : MeasurableSingletonClass (Tape ℤ) := ⟨fun _ => trivial⟩

variable {α : Type} [MeasurableSpace α] {X Y : α → Tape ℝ}

/-- The integer tape obtained from any measurable clock is a countable random variable. -/
def ScheduleMeasurable (X : α → Tape ℝ) : Prop :=
  ∀ g : ℝ → ℤ, Measurable g → Measurable (fun x => retime g (X x))

lemma schedule_const (w : Tape ℝ) : ScheduleMeasurable (fun _ : α => w) :=
  fun _ _ => measurable_const

lemma ScheduleMeasurable.cons (h : ScheduleMeasurable X) {T : α → ℝ} (p : Measurable T)
    (i : ℕ) : ScheduleMeasurable (fun x => (T x,i)::X x) := by
  intro g hg
  exact (measurable_of_countable (fun z : ℤ × Tape ℤ => (z.1,i)::z.2)).comp
    ((hg.comp p).prodMk (h g hg))

lemma ScheduleMeasurable.append (h : ScheduleMeasurable X) (k : ScheduleMeasurable Y) :
    ScheduleMeasurable (fun x => X x ++ Y x) := by
  intro g hg
  simp only [retime_append]
  exact (measurable_of_countable (fun z : Tape ℤ × Tape ℤ => z.1 ++ z.2)).comp
    ((h g hg).prodMk (k g hg))

lemma schedule_list (w : List ((α → ℝ) × ℕ)) (h : ∀ z ∈ w, Measurable z.1) :
    ScheduleMeasurable (fun x => w.map fun z => (z.1 x,z.2)) := by
  induction w with
  | nil => exact schedule_const []
  | cons z w ih =>
    exact (ih (fun y e => h y (List.mem_cons_of_mem _ e))).cons
      (h z List.mem_cons_self) z.2

lemma schedule_retime (w : Tape ℝ) (g : α → ℝ → ℝ) (h : ∀ t, Measurable fun x => g x t) :
    ScheduleMeasurable (fun x => retime (g x) w) := by
  induction w with
  | nil => exact schedule_const []
  | cons z _ ih => exact ih.cons (h z.1) z.2

lemma schedule_move (w : Tape ℝ) {T : α → ℝ} (p : Measurable T) :
    ScheduleMeasurable (fun x => move (T x) w) :=
  schedule_retime w _ fun _ => measurable_const.add p

lemma ScheduleMeasurable.readout (h : ScheduleMeasurable X) {g : ℝ → ℤ} (k : Measurable g)
    (F : Tape ℤ → ℂ) : Measurable (fun x => F (retime g (X x))) :=
  (measurable_of_countable F).comp (h g k)

lemma round_measurable (G : Grid I) (j : I) : Measurable (G.round j) :=
  (measurable_id.div_const _).floor

lemma thermal_measurable (G : Grid I) (l : ℕ) (j : I) (h : ScheduleMeasurable X) :
    Measurable (fun x => G.thermal l (X x) j) :=
  h.readout (G.round_measurable j) (moment (G.beta j) l (G.loops j))

theorem HasLimit.measurable [f.NeBot] [f.IsCountablyGenerated] (a : G.HasLimit f l S)
    (h : ScheduleMeasurable X) : Measurable (fun x => S (X x)) :=
  measurable_of_tendsto_metrizable' f (fun j => G.thermal_measurable l j h)
    (tendsto_pi_nhds.mpr fun x => a.all (X x))

end Grid

#print axioms Grid.schedule_const
#print axioms Grid.ScheduleMeasurable.cons
#print axioms Grid.ScheduleMeasurable.append
#print axioms Grid.schedule_list
#print axioms Grid.schedule_retime
#print axioms Grid.schedule_move
#print axioms Grid.ScheduleMeasurable.readout
#print axioms Grid.round_measurable
#print axioms Grid.thermal_measurable
#print axioms Grid.HasLimit.measurable

end YMCS.Torus.WilsonLoop.Time
