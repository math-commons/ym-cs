import SlabRankCost

/-!
# Continuity of the word form for varying coefficients and varying boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Shell.LocalPhase

def quad (B : Fin m → Fin m → ℂ) (z : Fin m → ℂ) :=
  (∑ i, ∑ j, z i * conj (z j) * B i j).re

lemma inner_blend (β : ℝ) (l : ℕ) (F : Fin m → Field N → ℂ) (h : ∀ i, Continuous (F i))
    (z : Fin m → ℂ) :
    (innerRP β l (blend F z) (blend F z)).re =
      quad (fun i j => innerRP β l (F i) (F j)) z := by
  let B (i j : Fin m) (U : Field N) := z i * conj (z j) * (F i U * conj (F j (reflectField U)))
  have b (i j) : Continuous (B i j) :=
    continuous_const.mul ((h i).mul (Complex.continuous_conj.comp ((h j).comp XJ.reflect_cont)))
  have s (i j) : z i * conj (z j) * innerRP β l (F i) (F j) =
      expectation β l (B i j) := (expect_factor ..).symm
  have row (i : Fin m) := sum_mean β l (B i) (b i)
  simp only [quad,s,row]
  rw [sum_mean β l _ (fun i => continuous_finsetSum _ (fun j _ => b i j))]
  refine congrArg Complex.re (congrArg (expectation β (l:ℤ)) (funext fun U => ?_))
  simp only [Padding.blend,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold B
  ring

variable {ι : Type} {J : Filter ι} {Z : ι → Fin m → ℂ} {z : Fin m → ℂ}
    {A : ι → Fin m → Fin m → ℂ} {B : Fin m → Fin m → ℂ}

lemma quad_limit (h : Tendsto Z J (𝓝 z))
    (v : ∀ i j, Tendsto (fun a => A a i j) J (𝓝 (B i j))) :
    Tendsto (fun a => quad (A a) (Z a)) J (𝓝 (quad B z)) := by
  have y := tendsto_pi_nhds.mp h
  exact (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => ((y i).mul
      (Complex.continuous_conj.continuousAt.tendsto.comp (y j))).mul (v i j))

lemma compact_coeff [J.NeBot] {P : ι → (Fin m → ℂ) → Prop}
    (h : ∀ᶠ i in J, ∃ z, ‖z‖ = 1 ∧ P i z) :
    ∃ (Z : ι → Fin m → ℂ) (z : Fin m → ℂ), ‖z‖ = 1 ∧
      Tendsto Z (Ultrafilter.of J : Filter ι) (𝓝 z) ∧ ∀ᶠ i in J, P i (Z i) := by
  let Q (i : ι) (z : Fin m → ℂ) := ‖z‖ = 1 ∧ P i z
  let g (i : ι) := if t : ∃ z, Q i z then t.choose else 0
  have e : ∀ᶠ i in J, Q i (g i) := h.mono fun i t => by
    rw [show g i = _ from dif_pos (show ∃ z, Q i z from t)]
    exact t.choose_spec
  have y := (isCompact_sphere (0 : Fin m → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map g (Ultrafilter.of J))
  rw [Ultrafilter.coe_map,le_principal_iff] at y
  obtain ⟨b,v,u⟩ := y (show ∀ᶠ i in (Ultrafilter.of J : Filter ι), g i ∈
      Metric.sphere (0 : Fin m → ℂ) 1 from
    (e.mono fun i p => by simpa [Metric.mem_sphere] using p.1).filter_mono (Ultrafilter.of_le J))
  exact ⟨g,b,by simpa [Metric.mem_sphere] using v,u,e.mono fun i p => p.2⟩

#print axioms inner_blend
#print axioms quad_limit
#print axioms compact_coeff

end YMCS.Marked.InfiniteBox
