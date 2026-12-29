import CircuitMesh

/-!
# Ground heat and the pressure-normalized partition have the same limiting value
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
open Torus Torus.ShortTrace Torus.ObservationGrid
open Torus.Bridge Chart
open Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts
open Five.Exterior.Counts.Crossover (Scale count)
open InfiniteBox.Discrete (number)
open Clover (Domain bulkWeight)
open Freeze (With Supported)
open Stress (bareList bare_valid unitWeight)
variable {l d p k n m : ℕ} {σ B : ℝ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι} {G : ι → Mesh 1}
variable {L U T X Y J K R S D M : ι → ℕ}
variable {F₀ G₀ : ι → Chart.Input → ℂ}

lemma heat_change (g : Scale φ G L) (p : Domain l d σ)
    (e : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 B)) :
    Tendsto (heatAt l (coupling G) (count G 0) (count G 1) (count G 2)) φ (𝓝 B) := by
  obtain ⟨_,w,r⟩ := g.window p
  have v := (Crossover.vanish w p (g.fits r 2) (g.fits r 0) (g.fits r 1)).1
  have y := e.mul v.neg.rexp
  rw [neg_zero,exp_zero,mul_one] at y
  refine y.congr fun i => ?_
  rw [bulkWeight,← exp_add,Crossover.adjust,heatAt]
  simp only [Crossover.count,coupling]
  congr 1
  ring

lemma Setting.change (a : Setting V G L l d σ) (x : InRange (↑V) L X)
    (y : InRange (↑V) L Y) (t : InRange (↑V) L T)
    (e : Tendsto (fun i => bulkWeight l (boxes G X Y T i)) (↑V) (𝓝 B)) :
    Tendsto (heatAt l (coupling G) X Y T) (↑V) (𝓝 B) := by
  refine (heat_change (a.scale x y t) a.domain e).congr' ?_
  filter_upwards [x.thick a.wide,y.thick a.wide,t.thick a.wide] with i h u w
  obtain ⟨r,s,f⟩ := resize_count (G i) h u w
  simp only [heatAt,Crossover.count,boxes,r,s,f]
  rfl

theorem Setting.heat (a : Setting V G L l d σ) (x : InRange (↑V) L X)
    (y : InRange (↑V) L Y) (t : InRange (↑V) L T) :
    ∃ z : ℝ, z ≠ 0 ∧ Tendsto (heatAt l (coupling G) X Y T) (↑V) (𝓝 z) := by
  have v := a.scale x y t
  obtain ⟨A,_,_,u⟩ := v.profile a.domain
  have e := (u _ _ v.self).2
  have p : 1 ≤ Crossover.curve A 1 :=
    ge_of_tendsto e (.of_forall fun _ => Clover.bulk_one _ _)
  exact ⟨_,(zero_lt_one.trans_le p).ne',a.change x y t e⟩

#print axioms heat_change
#print axioms Setting.change
#print axioms Setting.heat

end YMCS.Marked.Corner.Circuit
