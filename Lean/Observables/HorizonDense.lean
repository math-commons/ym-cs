import HorizonProject

/-!
# Uniformly bounded functions pass from words to the whole space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

variable {ι Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J : Filter ι}

theorem extend_zero (a : Realizes l φ) {D : ι → E → Z}
    (add : ∀ i x y, D i (x+y) = D i x + D i y)
    (smul : ∀ i (c : ℂ) x, D i (c • x) = c • D i x)
    (p : 0 < C) (b : ∀ i x, ‖D i x‖ ≤ C*‖x‖)
    (f : ∀ x, Tendsto (fun i => D i (φ x)) J (𝓝 0)) (x : E) :
    Tendsto (fun i => D i x) J (𝓝 0) := by
  have w (y : E) (e : y ∈ Submodule.span ℂ (Set.range φ)) :
      Tendsto (fun i => D i y) J (𝓝 0) := by
    induction e using Submodule.span_induction with
    | mem x q => obtain ⟨j,rfl⟩ := q;exact f j
    | zero =>
      have q (i) : D i 0 = 0 := by simpa using smul i 0 0
      simp only [q];exact tendsto_const_nhds
    | add x y _ _ r s => simpa only [add,add_zero] using r.add s
    | smul c x _ r => simpa only [smul,smul_zero] using r.const_smul c
  refine Metric.tendsto_nhds.mpr fun ε h => ?_
  obtain ⟨y,m,e⟩ := Metric.mem_closure_iff.mp (a.dense x) (ε/2/C) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ p,mul_comm] at e
  filter_upwards [Metric.tendsto_nhds.mp (w y m) _ (half_pos h)] with i t
  rw [dist_zero_right] at t ⊢
  rw [← sub_add_cancel x y,add]
  exact (norm_add_le _ _).trans_lt (by linarith only [t,e,b i (x-y)])

#print axioms extend_zero

end YMCS.Marked.InfiniteBox.Space
