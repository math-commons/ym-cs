import CutLengthBand
/-!
# Arbitrary refining even tori with positive limiting side lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

structure Family (lmt : Filter I) (W : I → Shape) (b : I → ℝ) (L : Period) : Prop where
  live : L ∈ sizes
  escapes : Tendsto b lmt atTop
  parity : ∀ᶠ i in lmt, EvenBox (W i)
  spans : ∀ a : Axis, Tendsto (fun i => 4 / b i * ((W i a).val:ℝ)) lmt (𝓝 (L a))

lemma legal (e : EvenBox N) (a : Axis) : 2 ≤ (N a).val := by
  obtain ⟨r,y⟩ := e a
  rw [y,endIndex]
  omega

def chart (N : Shape) (β : ℝ) : Mesh 1 :=
  if u : EvenBox N ∧ Above 0 β then
    ⟨4/β,div_pos (by norm_num) u.2.pos,N,legal u.1,(anchor u.2).choose,
      (anchor u.2).choose_spec.1,(anchor u.2).choose_spec.2⟩
  else (⟨1,4,2,one_pos,by decide,by decide⟩ : FiveBox.Schedule).mesh 0 (CapSignal.panel 0 1)

lemma Family.good (a : Family lmt W b L) :
    ∀ᶠ i in lmt, EvenBox (W i) ∧ Above 0 (b i) :=
  a.parity.and ((a.escapes.eventually (eventually_ge_atTop (base 0))).mono fun _ e => ⟨e⟩)

theorem Family.charts (a : Family lmt W b L) :
    Tendsto (fun i => chart (W i) (b i)) lmt (approach thermalNode L) := by
  apply tendsto_comap_iff.mpr
  refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr fun t => ?_)
  · refine (tendsto_const_nhds (x:=(4:ℝ)) |>.div_atTop a.escapes).congr' ?_
    filter_upwards [a.good] with i u
    simp [chart,u]
  refine (a.spans t).congr' ?_
  filter_upwards [a.good] with i u
  simp [chart,u,lengths]

theorem Family.log_value (a : Family lmt W b L) (v : Candidate 1 k P) :
    Tendsto (fun i => Five.readLog 1 k (chart (W i) (b i))) lmt
      (𝓝 (ObservationGrid.relative P 1 L)) :=
  Five.mesh_log one_pos v one_pos a.live a.charts

#print axioms legal
#print axioms Family.good
#print axioms Family.charts
#print axioms Family.log_value

end Physical

end YMCS.Marked.FiniteLevel.Flow
