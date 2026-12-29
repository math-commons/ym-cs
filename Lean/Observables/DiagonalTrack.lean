import DiagonalSchedule

/-!
# Bounded unwrapped sites in growing periods eventually enter the compact comparison domain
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}
variable {δ η : ℕ → ℝ}

def phases (O : ι → Observation 1 m) (i : ι) := (sample (O i)).2

def sizesOf (O : ι → Observation 1 m) (i : ι) := lengths (O i).grid

lemma phase_limit (g : Escape φ (sizesOf O)) (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    (k : Fin m) (j : Axis) : Tendsto (fun i => phases O i k j) φ (𝓝 0) := by
  refine (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp v k) j).div_atTop (g j))).congr'
    ((g j).eventually (eventually_gt_atTop 0) |>.mono ?_)
  intro i h
  exact mul_div_cancel_right₀ _ h.ne'

lemma separated_track (h : Function.Injective ξ) (v : Tendsto Y₀ φ (𝓝 ξ))
    (g : Tendsto J φ atTop) :
    ∀ᶠ i in φ, ∀ a b, a ≠ b → exp (-(J i:ℝ)) ≤ dist (Y₀ i a) (Y₀ i b) := by
  have w := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp g)
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  by_cases e : a = b
  · exact Eventually.of_forall fun _ f => (f e).elim
  have d := (tendsto_pi_nhds.mp v a).dist (tendsto_pi_nhds.mp v b)
  exact (w.eventually_lt d (dist_pos.mpr fun x => e (h x))).mono fun _ y _ => y.le

theorem compact_track (g : Escape φ (sizesOf O)) (h : Function.Injective ξ)
    (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) :
    ∀ᶠ i in φ, sample (O i) ∈ compactData m (indexBox (sizesOf O i)) := by
  have a := eventually_all.mpr fun j => (g j).eventually (eventually_ge_atTop 1)
  have b : ∀ᶠ i in φ, ∀ k j, phases O i k j ∈ Set.Icc (-(1/4)) (1/4) :=
    eventually_all.mpr fun k => eventually_all.mpr fun j =>
      (phase_limit g v k j).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [a,b,separated_track h v g.index] with i p q w
  exact ⟨⟨⟨p,bounded_index _⟩,fun k j => (q k j).1,fun k j => (q k j).2⟩,w⟩

#print axioms phase_limit
#print axioms separated_track
#print axioms compact_track

end YMCS.Marked.InfiniteBox
