import LoopTimeWindow
/-!
# Scalar Wilson channels and unit-width slab measurements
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

/-- The open unit interval, so collision faces are never charged. -/
def slit : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance slit_probability : IsProbabilityMeasure slit where
  measure_univ := by simp [slit]

lemma on_slit : ∀ᵐ t ∂slit, 0 < t.toNNReal :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ p => Real.toNNReal_pos.mpr p.1

def scan (S : Data) (v : TestWord) (t : ℝ≥0) : ℂ := overlap S (witness v) (later t (witness v))

def lowerByOne (g : ℝ≥0 → ℂ) (t : ℝ≥0) := g t - g (t+1)

def scanBend (S : Data) (v : TestWord) := lowerByOne (lowerByOne (scan S v))

def trialSize (S : Data) (v : TestWord) (n : ℕ) : ℝ :=
  (∫ z : ℝ × ℝ, scanBend S v ((n:ℝ≥0)+n+z.1.toNNReal+z.2.toNNReal) ∂slit.prod slit).re

def trialEnergy (S : Data) (v : TestWord) (n : ℕ) : ℝ :=
  (∫ t : ℝ, lowerByOne (scanBend S v) ((n:ℝ≥0)+n+t.toNNReal) ∂slit).re

namespace Grid
variable {I α : Type} [MeasurableSpace α] {f : Filter I}
  {F K : α → ℂ} {W D : I → α → ℂ}

lemma Smears.sub (h : Smears f W F) (k : Smears f D K) :
    Smears f (fun j t => W j t - D j t) (fun t => F t - K t) := by
  obtain ⟨c,p⟩ := h.bounded
  obtain ⟨b,q⟩ := k.bounded
  refine ⟨fun j => (h.measurable j).sub (k.measurable j),⟨c+b,?_⟩,
    fun t => (h.pointwise t).sub (k.pointwise t)⟩
  filter_upwards [p,q] with j a d t
  exact (norm_sub_le _ _).trans (add_le_add (a t) (d t))

lemma Smears.integral [f.IsCountablyGenerated] (h : Smears f W F) (ν : Measure α)
    [IsFiniteMeasure ν] :
    Tendsto (fun j => ∫ t, W j t ∂ν) f (𝓝 (∫ t, F t ∂ν)) := by
  simpa only [one_mul] using h.weighted (integrable_const (μ:=ν) (1:ℂ))

variable (R : Readings f S) (v : TestWord)

lemma Readings.scan {T : α → ℝ≥0} (a : Measurable T) :
    Smears f (fun j t => Time.scan (R.readAt j) v (T t)) (fun t => Time.scan S v (T t)) :=
  R.smears ((schedule_const _).append (schedule_move _ (NNReal.continuous_coe.measurable.comp a)))

lemma Readings.second {T : α → ℝ≥0} (a : Measurable T) :
    Smears f (fun j t => scanBend (R.readAt j) v (T t)) (fun t => scanBend S v (T t)) := by
  have b := a.add (measurable_const (a:=(1:ℝ≥0)))
  have c := b.add (measurable_const (a:=(1:ℝ≥0)))
  exact ((R.scan v a).sub (R.scan v b)).sub ((R.scan v b).sub (R.scan v c))

variable [f.IsCountablyGenerated]

theorem Readings.trial_size (n : ℕ) :
    Tendsto (fun j => trialSize (R.readAt j) v n) f (𝓝 (trialSize S v n)) := by
  let T := fun z : ℝ × ℝ => (n:ℝ≥0)+n+z.1.toNNReal+z.2.toNNReal
  have a : Measurable T := (by unfold T; fun_prop : Continuous T).measurable
  exact Complex.continuous_re.continuousAt.tendsto.comp
    ((R.second v a).integral (slit.prod slit))

theorem Readings.trial_energy (n : ℕ) :
    Tendsto (fun j => trialEnergy (R.readAt j) v n) f (𝓝 (trialEnergy S v n)) := by
  let T := fun t : ℝ => (n:ℝ≥0)+n+t.toNNReal
  have a : Measurable T := (by unfold T; fun_prop : Continuous T).measurable
  have b := a.add (measurable_const (a:=(1:ℝ≥0)))
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (((R.second v a).sub (R.second v b)).integral slit)
end Grid

#print axioms slit_probability
#print axioms on_slit
#print axioms Grid.Smears.sub
#print axioms Grid.Smears.integral
#print axioms Grid.Readings.scan
#print axioms Grid.Readings.second
#print axioms Grid.Readings.trial_size
#print axioms Grid.Readings.trial_energy

end YMCS.Torus.WilsonLoop.Time
