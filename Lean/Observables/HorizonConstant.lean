import HorizonUniform

/-!
# Identification of the spatial cluster constant with the full stationary projection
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

variable {Z₁ : ℂ}

lemma clock_norm (t : ℝ) (p : 0 ≤ t) : ‖clock t‖ = t := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg p).mpr fun j => ?_) ?_
  · simp only [clock]
    split <;> simp [abs_of_nonneg p,p]
  simpa only [clock,if_true,Real.norm_eq_abs,abs_of_nonneg p] using norm_le_pi_norm (clock t) 2

lemma UniformTail.vertical (v : 0 < μ) (q : UniformTail μ (corr l P D) Z₁) :
    Tendsto (fun t => corr l P D (clock t)) atTop (𝓝 Z₁) := by
  obtain ⟨b,c,i,_,e⟩ := q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (Cylinder.exp_fades v c)
  filter_upwards [eventually_ge_atTop b] with t p
  have h := clock_norm t (i.le.trans p)
  simpa only [h] using e (clock t) (by rwa [h])

def plateau (l : ℕ) (P : Plan m) (D : Plan n) :=
  limUnder atTop (fun t => corr l P D (clock t))

lemma plateau_eq (v : 0 < μ) (q : UniformTail μ (corr l P D) Z₁) :
    plateau l P D = Z₁ := (q.vertical v).limUnder_eq

lemma temporal_entry (g : Theory l A φ) (x y : StateWord) (t : ℝ≥0) :
    ⟪φ y,A.T t (φ x)⟫_ℂ = InfiniteBox.sign y.data * corr l x.data (reflect y.data) (clock t) := by
  rw [g.shifts.2,g.products.inner]
  rfl

theorem identify [CompleteSpace E] (g : Theory l A φ) (v : 0 < μ) (q : Gap A μ)
    (x y : StateWord) (b : UniformTail μ (corr l x.data (reflect y.data)) Z₁) :
    InfiniteBox.sign y.data * Z₁ = ⟪φ y,vacuumPart A (φ x)⟫_ℂ := by
  have f := (tendsto_const_nhds (x:=φ y)).inner (time_limit v q 0 (φ x)) (𝕜:=ℂ)
  refine tendsto_nhds_unique ((b.vertical v).const_mul _) (f.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t e
  rw [temporal_entry g,sub_zero,Real.coe_toNNReal _ e]

#print axioms clock_norm
#print axioms UniformTail.vertical
#print axioms plateau_eq
#print axioms temporal_entry
#print axioms identify

end YMCS.Marked.InfiniteBox.Space
