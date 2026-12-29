import FourStripSeparation
import EssentialOrbit

/-!
# Exchanging the stationary and spatial limits using uniform decay on a tail
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

variable {z' y' : StateWord} {J K : ℝ → StateWord}
  {U : Period → E →L[ℂ] E} {s₀ t₀ : ℝ≥0}

lemma exchange_limits {f : ℕ → ℝ → ℂ} {u : ℝ → ℂ} {v : ℕ → ℂ}
    (p : ∀ t, Tendsto (f t) atTop (𝓝 (v t)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᶠ L in atTop, dist (f t L) (u L) < ε) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ Tendsto v atTop (𝓝 z) := by
  have e (ε : ℝ) (i : 0 < ε) :
      ∀ᶠ t in atTop, ∀ᶠ L in atTop, dist (u L) (v t) < ε := by
    filter_upwards [h (ε/2) (half_pos i)] with t k
    filter_upwards [k,Metric.tendsto_nhds.mp (p t) (ε/2) (half_pos i)] with L a b
    rw [dist_comm] at a
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add a b).trans_eq (add_halves _))
  have b : Cauchy (Filter.map u atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε i => ?_⟩
    obtain ⟨t,a⟩ := (e (ε/2) (half_pos i)).exists
    refine ⟨{x | dist x (v t) < ε/2},a,fun x hx y hy => ?_⟩
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (show dist x (v t) < ε/2 from hx) hy).trans_eq (add_halves _))
  obtain ⟨z,a⟩ := cauchy_iff_exists_le_nhds.mp b
  refine ⟨z,a,Metric.tendsto_nhds.mpr fun ε i => ?_⟩
  filter_upwards [e (ε/2) (half_pos i)] with t k
  obtain ⟨L,d,w⟩ := (k.and (Metric.tendsto_nhds.mp (show Tendsto u atTop (𝓝 z) from a)
    (ε/2) (half_pos i))).exists
  rw [dist_comm] at d
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add d w).trans_eq (add_halves _))

variable [CompleteSpace E]

lemma uniform_error (g : Gap A μ) (v : 0 < μ)
    {B D : ℝ} (b : 0 ≤ D)
    (h : ∀ᶠ L in atTop, ‖φ (J L)‖ ≤ B) (k : ∀ᶠ L in atTop, ‖φ (K L)‖ ≤ D)
    (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L in atTop,
    dist (⟪φ (K L),A.T n (φ (J L))⟫_ℂ)
      (⟪vacuumPart A (φ (K L)),vacuumPart A (φ (J L))⟫_ℂ) < ε := by
  have i := (Cylinder.exp_fades v (D*B)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [i.eventually (gt_mem_nhds e)] with n o
  filter_upwards [h,k] with L w z
  rw [dist_eq_norm,← Doubling.vacuum_left,← _root_.inner_sub_right]
  refine (norm_inner_le_norm _ _).trans_lt ((mul_le_mul z (vac_decay g _ _)
    (norm_nonneg _) b).trans_lt ?_)
  have u := (rest_norm A _).trans w
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (exp_pos _).le) b).trans_lt ?_
  rw [NNReal.coe_natCast,neg_mul,mul_comm (n:ℝ),← neg_mul,mul_comm (exp _),← mul_assoc]
  exact o

#print axioms exchange_limits
#print axioms uniform_error

end YMCS.Marked.InfiniteBox.FourStrip
