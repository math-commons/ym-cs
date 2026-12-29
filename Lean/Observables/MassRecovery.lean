import MassHighest

/-!
# The finite maxima recover the exact contraction constant, with zero for a trivial sector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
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

def factor (l : ℕ) := if Survives l then exp (-gap l)^2 else 0

lemma factor_nn (l : ℕ) : 0 ≤ factor l := by unfold factor; split <;> positivity

theorem factor_pos (l : ℕ) : 0 < factor l ↔ Survives l := by
  unfold factor
  split
  · exact iff_of_true (by positivity) ‹Survives l›
  simp [‹¬Survives l›]

lemma factor_ub (s : Scalar l r) (x : StateWord) :
    curvature l x 1 ≤ factor l * curvature l x 0 := by
  rw [factor]
  split
  · exact (step_iff s).mp ((threshold s ‹Survives l›).mpr le_rfl) x
  rw [zero_mul]
  exact le_of_not_gt fun a => ‹¬Survives l› ⟨x,(live_iff s x).mpr a⟩

theorem model_le (s : Scalar l r) (u : ℕ → Trial) (n : ℕ) : model l u n ≤ factor l := by
  refine highest_le fun j _ => ?_
  rw [measured_eq]
  exact fraction_le n (factor_nn l) (factor_ub s _)

lemma close_rate (a : B < exp (-μ)^2) : ∃ ν, μ < ν ∧ B < exp (-ν)^2 := by
  have d : Continuous (fun t : ℝ => exp (-t)^2) := by fun_prop
  have u := ((d.tendsto μ).eventually (lt_mem_nhds a)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi μ))
  obtain ⟨ν,p,q⟩ := (u.and self_mem_nhdsWithin).exists
  exact ⟨ν,q,p⟩

theorem model_limit (s : Scalar l r) {u : ℕ → Trial} (h : Function.Surjective u) :
    Tendsto (model l u) atTop (𝓝 (factor l)) := by
  refine tendsto_order.2 ⟨fun B b => ?_, fun _ e => Eventually.of_forall
    fun n => (model_le s u n).trans_lt e⟩
  by_cases v : Survives l
  · rw [factor,if_pos v] at b
    obtain ⟨ν,a,d⟩ := close_rate b
    obtain ⟨q,p⟩ := (rational_iff s v).mp a
    obtain ⟨j,rfl⟩ := h q
    have z := ((witness s _).mp p).1
    rw [excess,sub_pos] at p
    have y : B < max (curvature l (word (u j)) 1) 0 / curvature l (word (u j)) 0 := by
      rw [lt_div_iff₀ z]
      exact ((mul_lt_mul_of_pos_right d z).trans p).trans_le (le_max_left _ _)
    filter_upwards [eventually_ge_atTop j,(fraction_limit z _).eventually (lt_mem_nhds y)] with n o e
    exact lt_of_lt_of_le e (le_highest (fun i => measured n (response l (word (u i)))) o)
  rw [factor,if_neg v] at b
  exact Eventually.of_forall fun n => lt_of_lt_of_le b ((fraction_nn _ _ _).trans
    (le_highest (fun i => measured n (response l (word (u i)))) (Nat.zero_le n)))

#print axioms factor_nn
#print axioms factor_pos
#print axioms factor_ub
#print axioms model_le
#print axioms close_rate
#print axioms model_limit

end YMCS.Marked.InfiniteBox.Mass
