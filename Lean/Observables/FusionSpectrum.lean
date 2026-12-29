import FusionHigh

/-!
# The high-energy witnesses escape every finite-dimensional subspace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

open Elementary
open scoped NNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}
variable {label : Label} {τ : ℝ} {s : ℝ≥0} {g : Period} {z : ℂ}
variable {time : ι → ℝ} {center : ι → Period}

lemma High.norm (h : High L) (p : 0 < s) : 1 ≤ ‖(1 : V →L[ℂ] V) - L.T s‖ := by
  by_contra! v
  obtain ⟨x,_,u,b⟩ := h s p _ (sub_pos.mpr v)
  have z := ((1: V →L[ℂ] V) - L.T s).le_opNorm x
  rw [u,mul_one] at z
  change ‖x-L.T s x‖ ≤ ‖(1: V →L[ℂ] V)-L.T s‖ at z
  have i := norm_sub_norm_le x (L.T s x)
  linarith only [u,b,z,i]

lemma compact_time (g : Theory l L φ) {S : Set V} (c : IsCompact S) (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ≥0), ∀ y ∈ S, dist (L.T t y) y < ε := by
  obtain ⟨F,j,b⟩ := Metric.totallyBounded_iff.mp c.totallyBounded (ε/3) (by positivity)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ≥0), ∀ y ∈ F, dist (L.T t y) y < ε/3 := by
    refine (eventually_all_finite j).mpr fun y _ => ?_
    have a := ((g.continuous y).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    rw [L.start] at a
    exact Metric.tendsto_nhds.mp a _ (by positivity)
  filter_upwards [h] with t v
  intro y i
  obtain ⟨x,z,e⟩ := Set.mem_iUnion₂.mp (b i)
  have m := Metric.mem_ball.mp e
  have q : dist (L.T t y) (L.T t x) ≤ dist y x := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact L.contract _ _
  refine (dist_triangle _ (L.T t x) _).trans_lt
    ((add_le_add q (dist_triangle _ x _)).trans_lt ?_)
  rw [dist_comm x y]
  linarith only [m,v x z]

theorem High.escape (h : High L) (g : Theory l L φ) (p : 0 < s)
    (c : 0 < ε) {S : Set V} (q : IsCompact S) :
    ∃ x, CommonTime.excited L x ∧ ‖x‖ = 1 ∧ ‖L.T s x‖ < ε ∧
      ∀ y ∈ S, ‖⟪x,y⟫_ℂ‖ ≤ ε*(1+‖y‖) := by
  obtain ⟨t,b,a,i⟩ := ((compact_time g q c).and
    ((eventually_lt_nhds p |>.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ≥0))))).exists
  obtain ⟨x,d,k,m⟩ := h t i ε c
  refine ⟨x,d,k,(CommonTime.decreasing L a.le _).trans_lt m,fun y j => ?_⟩
  have u := b y j
  rw [dist_comm,dist_eq_norm] at u
  have e : ⟪x,y⟫_ℂ = ⟪x,y-L.T t y⟫_ℂ + ⟪L.T t x,y⟫_ℂ := by
    rw [_root_.inner_sub_right,L.symm,sub_add_cancel]
  rw [e,mul_add,mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm x _).trans (by rw [k,one_mul]; exact u.le)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right m.le (norm_nonneg _))

theorem High.infinite (h : High L) (g : Theory l L φ) (W : Submodule ℂ V)
    [FiniteDimensional ℂ W] :
    ∃ x, CommonTime.excited L x ∧ x ∉ W := by
  letI := FiniteDimensional.proper ℂ W
  have a := (isCompact_sphere (0:W) 1).image W.subtypeL.continuous
  obtain ⟨x,e,v,_,u⟩ := h.escape g one_pos (by norm_num : (0:ℝ)<1/4) a
  refine ⟨x,e,fun i => ?_⟩
  have m : (⟨x,i⟩:W) ∈ Metric.sphere (0:W) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact v
  have y := u x ⟨_,m,rfl⟩
  rw [inner_self_eq_norm_sq_to_K,v] at y
  norm_num at y

#print axioms High.norm
#print axioms compact_time
#print axioms High.escape
#print axioms High.infinite

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
