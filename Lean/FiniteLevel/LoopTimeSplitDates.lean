import LoopTimeParametric
/-!
# Coincidences can be split precisely when the full dynamics is continuous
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

open scoped NNReal InnerProductSpace
open UnitTime

variable {α : Type}

lemma Robust.sequential [f.NeBot] (b : G.Robust f l S) (a : G.HasLimit f l S)
    {P : Family α} {u : ℕ → α} {x : α} (c : Lawful P u x atTop) :
    Tendsto (fun n => S (realize P (u n))) atTop (𝓝 (S (realize P x))) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  by_contra! e
  obtain ⟨φ,d,g⟩ := extraction_of_frequently_atTop e
  obtain ⟨r,m,h⟩ := a.diagonal (fun n => realize P (u (φ n)))
  have k : Lawful P (fun j => u (φ (r j))) x f :=
    fun z t => (c z t).comp (d.tendsto_atTop.comp m)
  have t : Tendsto (fun j => S (realize P (u (φ (r j))))) f (𝓝 (S (realize P x))) :=
    (moving a.grows b k).congr_dist h
  obtain ⟨j,s⟩ := (Metric.tendsto_nhds.mp t ε p).exists
  exact s.not_ge (g _)

lemma Robust.continuous [f.NeBot] (b : G.Robust f l S) (a : G.HasLimit f l S)
    [TopologicalSpace α] [SequentialSpace α] {P : Family α} (c : ∀ z ∈ P, Continuous z.1) :
    Continuous (fun x => S (realize P x)) := by
  rw [continuous_iff_seqContinuous]
  intro u x h
  exact b.sequential a (P := P) (u := u) (x := x)
    (fun z t => (c z t).continuousAt.tendsto.comp h)

def ContinuousDates (S : Data) : Prop :=
  ∀ P : Family ℝ≥0, (∀ z ∈ P, Continuous z.1) → Continuous (fun x => S (realize P x))

theorem ContinuousDates.noJump (c : ContinuousDates S) : NoJump S := by
  intro x
  let P : Family ℝ≥0 := retime (fun r (_ : ℝ≥0) => -r) x.word ++ retime (fun r (t : ℝ≥0) => r+(t:ℝ)) x.word
  have h (z) (t : z ∈ P) : Continuous z.1 := by
    rcases List.mem_append.mp t with p|p <;>
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp p <;> dsimp <;> fun_prop
  have e (t) : realize P t = reverse x.word ++ (History.later t x).word := by
    simp only [realize,P,retime_append,retime_retime,reverse,History.later,move]
  simpa only [e,overlap] using (c P h).continuousAt (x := 0)

theorem HasLimit.robust_iff [f.NeBot] (a : G.HasLimit f l S) :
    G.Robust f l S ↔ NoJump S :=
  ⟨fun b => ContinuousDates.noJump (fun _ c => b.continuous a c),a.robust⟩

theorem HasLimit.continuous_iff [f.NeBot] (a : G.HasLimit f l S) :
    ContinuousDates S ↔ NoJump S :=
  ⟨ContinuousDates.noJump,fun b _ c => (a.robust b).continuous a c⟩

end Grid

#print axioms Grid.Robust.sequential
#print axioms Grid.Robust.continuous
#print axioms Grid.ContinuousDates.noJump
#print axioms Grid.HasLimit.robust_iff
#print axioms Grid.HasLimit.continuous_iff

end YMCS.Torus.WilsonLoop.Time
