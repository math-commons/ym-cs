import EvenObservations
/-!
# Every separated fixed-torus correlation has an even admissible approximation
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {R : ℝ} {n m : ℕ} {X : Samples n} {O : ℕ → Observation R n}

lemma lift_grid (h : 0 < R) (g : Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X))) :
    Tendsto (fieldNode ∘ (doubled h ∘ O)) atTop (𝓝 (0,X)) := by
  have a : Tendsto (fun j => (O j).grid.a) atTop (𝓝 0) := g.fst_nhds
  have d : Tendsto (fun j => correction h (O j).grid) atTop (𝓝 1) := by
    have u := (tendsto_const_nhds (x:=R)).div
      (reference_limit (G:=fun j => (O j).grid) a) h.ne'
    rwa [div_self h.ne'] at u
  have r := (a.div_const 2).mul d
  rw [zero_div,zero_mul] at r
  have b : Tendsto (fun j => (sample (doubled h (O j))).2) atTop (𝓝 X.2) := by
    simp_rw [double_sample]
    exact g.snd_nhds.snd_nhds
  have c : Tendsto (fun j => lengths (doubled h (O j)).grid) atTop (𝓝 X.1) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp_rw [double_period]
    have t := (tendsto_pi_nhds.mp g.snd_nhds.fst_nhds i).mul d
    rw [mul_one] at t
    exact t
  exact r.prodMk_nhds (c.prodMk_nhds b)

theorem exists_even (h : 0 < R) (x : X ∈ separated n) :
    ∃ O : ℕ → Observation R n, (∀ j, even (O j)) ∧
      Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X)) := by
  let p : Fin n → Torus.Label := fun _ => ⟨(0,0),le_rfl⟩
  haveI e := ((Continuum.correlation_limit one_pos (0:ℤ) h p).2 X x).1
  haveI : (Torus.approach (fieldNode (R:=R)) X).IsCountablyGenerated := by
    unfold Torus.approach; infer_instance
  obtain ⟨O,g⟩ := exists_seq_tendsto (Torus.approach (fieldNode (R:=R)) X)
  exact ⟨doubled h ∘ O,fun _ => double_even h _,lift_grid h (tendsto_comap_iff.mp g)⟩

theorem simultaneous (h : 0 < R) (x : X ∈ separated n) :
    ∃ O : ℕ → Observation R n, (∀ j, even (O j)) ∧
      Tendsto (fieldNode ∘ O) atTop (𝓝 (0,X)) ∧
      ∀ (k : ℤ) (m : ℕ), n ≤ m → ∀ p : Fin n → Torus.Label,
        Tendsto (measured k m p ∘ O) atTop (𝓝 (Continuum.correlation one_pos k h p X)) := by
  obtain ⟨O,d,g⟩ := exists_even h x
  exact ⟨O,d,g,fun k _ u p => continuum h k u p x (Eventually.of_forall d) g⟩

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.lift_grid
#print axioms SiteCut.MomentCap.exists_even
#print axioms SiteCut.MomentCap.simultaneous

end FiveBox
end YMCS.Marked.FiniteLevel
