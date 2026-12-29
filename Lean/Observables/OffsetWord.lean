import OffsetRates

/-!
# Each word has the same excited edge at every nonzero spatial offset
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia.Offset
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

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

variable {ι : Type} {J : Filter ι} {B₀ : ι → Mesh 1}

variable [CompleteSpace E]

lemma excited_norm (A : CommonTime.Flow E) (x : E) (n : ℕ) :
    1 * weight A x n = ‖A.T n (x-vacuumPart A x)‖^2 := by
  rw [one_mul,map_sub,vac_fixed,weight]

theorem same_rates (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : 0 < ‖flat u‖) (x : StateWord) :
    BoundedAt (read l u x) μ ↔ BoundedAt (weight A (φ x)) μ := by
  rw [rate_iff _ _ (by norm_num : (0:ℝ)<2) (read_norm h g u x),
    rate_iff _ _ one_pos (excited_norm A (φ x))]
  exact time_band s h g a _ _ (exp_pos _).le

theorem same_signal (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : 0 < ‖flat u‖) (x : StateWord) :
    0 < read l u x 0 ↔ 0 < weight A (φ x) 0 := by
  have t : U u (φ x)-φ x = 0 ↔ φ x-vacuumPart A (φ x) = 0 := by
    rw [← remove s h g]
    exact recover s h g a (vac_rest A (φ x)) (V₀:=⊥)
      (fun y b => by change y = 0 at b; simp [b])
      (fun y b => by change y = 0 at b; simp [b])
      (by simp) 1
  rw [← mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2),read_norm h g,weight,
    Nat.cast_zero,A.start,A.start,sq_pos_iff,sq_pos_iff,norm_ne_zero_iff,norm_ne_zero_iff,
    not_iff_not,t]

lemma has_rate (s : Scalar l r) (g : Theory l A φ) (x : E) :
    ∃ μ : ℝ, 0 < μ ∧ BoundedAt (weight A x) μ := by
  obtain ⟨_,μ,v,t⟩ := scalar_gap s
  refine ⟨μ,v,‖x-vacuumPart A x‖^2,fun n => ?_⟩
  have e := pow_le_pow_left₀ (norm_nonneg _) (vac_decay (t g) x n) 2
  rwa [NNReal.coe_natCast,mul_pow] at e

theorem same_edge (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : 0 < ‖flat u‖) (p : 0 < read l u w₀ 0) :
    edge (read l u w₀) = edge (weight A (φ w₀)) := by
  obtain ⟨_,_,t⟩ := has_rate s g (φ w₀)
  have c := curve_norm g _ one_pos (excited_norm A _) ((same_signal s h g a _).mp p)
  have d := read_curve h g p
  have b := (same_rates s h g a _).mpr t
  exact le_antisymm
    ((c.optimal t).mp ((same_rates s h g a _).mp ((d.optimal b).mpr le_rfl)))
    ((d.optimal b).mp ((same_rates s h g a _).mpr ((c.optimal t).mpr le_rfl)))

#print axioms excited_norm
#print axioms same_rates
#print axioms same_signal
#print axioms has_rate
#print axioms same_edge

end YMCS.Marked.InfiniteBox.Inertia.Offset
