import HorizonAxes

/-!
# Every word has a limit against every other word along either spatial axis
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

variable [CompleteSpace E]

lemma time_limit (v : 0 < μ) (q : Gap A μ) (b : ℝ) (x : E) :
    Tendsto (fun t : ℝ => A.T (t-b).toNNReal x) atTop (𝓝 (vacuumPart A x)) := by
  have r : Tendsto (fun t : ℝ => t-b) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a+b)] with t w
    linarith
  have w := (Cylinder.exp_fades v ‖x-vacuumPart A x‖).comp r
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ w
  filter_upwards [eventually_ge_atTop b] with t p
  have i := vac_decay q x (t-b).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr p),neg_mul,mul_comm (t-b),← neg_mul,mul_comm (exp _)] at i
  exact i

lemma Picture.limit (h : Action φ U) (g : Theory l A φ) (v : 0 < μ) (q : Gap A μ)
    (p : Picture U A l P D k) :
    ∃ z : ℂ, Tendsto (fun t => corr l P D (axis k t)) atTop (𝓝 z) := by
  obtain ⟨σ,x,y,b,c,d,_,e⟩ := p
  refine ⟨_,((tendsto_const_nhds (x:=y)).inner (time_limit v q b x)
    (𝕜:=ℂ) |>.const_mul c).congr' ?_⟩
  filter_upwards [eventually_ge_atTop b] with t i
  have a := (e (axis k t) (by rwa [axial])).2
  rw [a,h.along g.products d]
  apply congrArg (fun t' : ℝ≥0 => c * ⟪y,A.T t' x⟫_ℂ)
  apply Subtype.ext
  change ((t-b).toNNReal:ℝ) = axis k t k - b
  rw [axial,Real.coe_toNNReal _ (sub_nonneg.mpr i)]

theorem spatial_limit (h : Action φ U) (g : Theory l A φ) (v : 0 < μ)
    (q : Gap A μ) (i : k ≠ 2) (x y : StateWord) :
    ∃ z : ℂ, Tendsto (fun t => ⟪φ y,U (axis k t) (φ x)⟫_ℂ) atTop (𝓝 z) := by
  obtain ⟨_,m⟩ := (picture h g x.upper.1 (reflect_inj y.upper.1) k).limit h g v q
  exact ⟨_,(m.const_mul (InfiniteBox.sign y.data)).congr fun t => by
    rw [travel_entry h g,flat_axial i]⟩

#print axioms time_limit
#print axioms Picture.limit
#print axioms spatial_limit

end YMCS.Marked.InfiniteBox.Space
