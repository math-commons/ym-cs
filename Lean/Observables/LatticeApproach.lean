import LatticeArbitrary

/-!
# Passing through variable fixed-torus limits without extracting sequences
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}
variable {L₀ : Period} {ξ : Locations m} {X : ι → Fin m → Axis → ℕ} {B₀ : ι → Mesh 1}
variable {F : Fin n → Vertex × Fin m} {U : Plan m}
open Five.Exterior.Slab.AlongTime.Lattice (SmallStart bootstrap)
open ThermalBound (Scalar)
variable {Z₀ : Period → ℝ}
variable {O : ι → Observation 1 m} {f : Period} {D₀ : ι → Period}
variable {Y₀ : ι → Locations m} {o : Observation 1 m} {V : Set (Locations m)}

lemma bind_limit {α β : Type*} [MetricSpace β] {f : α → β} {g : ι → β}
    {ψ : ι → Filter α} {z : β} (q : ∀ᶠ i in φ, Tendsto f (ψ i) (𝓝 (g i)))
    (h : Tendsto g φ (𝓝 z)) : Tendsto f (φ.bind ψ) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε v => eventually_bind.mpr ?_
  filter_upwards [q,Metric.tendsto_nhds.mp h _ (half_pos v)] with i a b
  filter_upwards [Metric.tendsto_nhds.mp a _ (half_pos v)] with j d
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add d b).trans_le (add_halves ε).le)

lemma from_bind {α β : Type*} [MetricSpace β] {f : α → β} {g : ι → β}
    {ψ : ι → Filter α} {z : β} (q : ∀ᶠ i in φ, (ψ i).NeBot ∧ Tendsto f (ψ i) (𝓝 (g i)))
    (h : Tendsto f (φ.bind ψ) (𝓝 z)) : Tendsto g φ (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε v => ?_
  filter_upwards [q,eventually_bind.mp (Metric.tendsto_nhds.mp h _ (half_pos v))] with i a b
  haveI := a.1
  exact (le_of_tendsto (a.2.dist tendsto_const_nhds)
    (b.mono fun _ e => e.le)).trans_lt (half_lt_self v)

lemma bind_growth {α : Type*} {f : α → ℝ} {g : ι → ℝ} {ψ : ι → Filter α}
    (q : ∀ i, Tendsto f (ψ i) (𝓝 (g i))) (h : Tendsto g φ atTop) :
    Tendsto f (φ.bind ψ) atTop := by
  refine tendsto_atTop.mpr fun R => eventually_bind.mpr ?_
  filter_upwards [h.eventually (eventually_gt_atTop R)] with i a
  exact ((q i).eventually (lt_mem_nhds a)).mono fun _ b => le_of_lt b

lemma unwrap_location (P : Plan m) (e : ∀ k, 0 < L₀ k) :
    unwrap (location P L₀) = P.pos := by
  funext j k
  exact div_mul_cancel₀ _ (e k).ne'

lemma eventually_clear (e : Escape φ D₀) (p : Fin m → Label)
    (h : Function.Injective ξ) (v : Tendsto Y₀ φ (𝓝 ξ)) :
    ∀ᶠ i in φ, Clear ⟨p,Y₀ i⟩ (D₀ i) := by
  have a := eventually_all.mpr fun k => (e k).eventually (eventually_ge_atTop 1)
  have b : ∀ᶠ i in φ, ∀ j k, Y₀ i j k / D₀ i k ∈ Set.Icc (-(1/4)) (1/4) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp v j) k).div_atTop (e k)).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [a,b,separated_track h v e.index] with i g q w
  refine data_separated m (indexBox (D₀ i))
    (show location ⟨p,Y₀ i⟩ (D₀ i) ∈ compactData m (indexBox (D₀ i)) from ?_)
  refine ⟨⟨⟨g,bounded_index _⟩,fun j k => (q j k).1,fun j k => (q j k).2⟩,?_⟩
  rw [Set.mem_setOf_eq,unwrap_location _ (fun k => one_pos.trans_le (g k))]
  exact w

#print axioms bind_limit
#print axioms from_bind
#print axioms bind_growth
#print axioms unwrap_location
#print axioms eventually_clear

end YMCS.Marked.InfiniteBox.Discrete
