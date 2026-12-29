import LevelDetermined
import LevelReal
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

def Traces (f : Period → ℝ) :=
  ContinuousOn f sizes ∧ Spectrum f ∧ Cycles f

lemma Candidate.traced (a : Candidate g k f) (p : 0 < g) : Traces f := by
  obtain ⟨_,_,v,w,u⟩ := a
  exact ⟨u.1,u.spec v w p,u.cycles v w p⟩

lemma Traces.slide_by (u : Traces f) (r : ℝ) : Traces (slide f r) :=
  ⟨u.1.add (by unfold massVol; fun_prop),u.2.1.move _,u.2.2.move _⟩

lemma Traces.at_time (u : Traces f) (p : 0 < x) (q : 0 < y) (r : 0 < t) :
    ContinuousAt (fun t => f (cell t x y)) t := by
  have h : Continuous (fun t => cell t x y) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have b : Tendsto (fun t => cell t x y) (𝓝 t) (𝓝[sizes] (cell t x y)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h.continuousAt,?_⟩
    filter_upwards [lt_mem_nhds r] with t' e
    exact cell_live e p q
  exact (u.1 _ (cell_live r p q)).tendsto.comp b

theorem Traces.list (u : Traces f) (p : 0 < x) (q : 0 < y) :
    ∃! X, HeatList (fun t => f (cell t x y)) X := by
  have h : MeshSpectrum (fun t => f (cell t x y)) :=
    fun t a => u.2.1 t _ _ a p q
  obtain ⟨X,e⟩ := h.realize (fun _ b => u.at_time p q b)
  exact ⟨X,e,fun _ b => b.unique e (Eventually.of_forall (fun _ => rfl)).frequently⟩

end
end YMCS.Torus.ObservationGrid
