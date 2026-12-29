import OffsetPowers

/-!
# A gap test at any prescribed nonzero spatial displacement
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

lemma leaves (a : 0 < ‖flat u‖) :
    Tendsto (fun k : ℕ => ‖flat (k • u)‖) atTop atTop := by
  refine ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const a).congr fun k => ?_
  have e : flat (k • u) = (k:ℝ) • flat u := by
    rw [Nat.cast_smul_eq_nsmul]
    funext i
    by_cases b : i = 2 <;> simp only [Space.flat,Pi.smul_apply,b,if_true,if_false,smul_zero]
  rw [e,norm_smul,Real.norm_eq_abs,Nat.abs_cast]

variable [CompleteSpace E]

lemma read_limit (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (a : 0 < ‖flat u‖) (x : StateWord) (n : ℕ) :
    Tendsto (fun k : ℕ => read l (k • u) x n) atTop (𝓝 (weight A (φ x) n)) := by
  let y := A.T n (φ x)
  have p := mixing s h g (γ:=fun k : ℕ => k • u) (leaves a) y y
  rw [show ⟪y,vacuumPart A y⟫_ℂ = (‖vacuumPart A (φ x)‖^2:ℝ) from entry_proj A _ _] at p
  have e := ((Complex.continuous_re.tendsto _).comp p).const_sub (‖A.T n (φ x)‖^2)
  rw [Complex.ofReal_re,weight_split,add_sub_cancel_right] at e
  refine e.congr fun k => ?_
  rw [read,← g.products.inner,← g.products.inner,← g.shifts.2,← g.shifts.2,← h.2,
    ← h.time g,Complex.sub_re,← RCLike.re_to_complex,inner_self_eq_norm_sq,weight_split]
  rfl

theorem criterion (s : Scalar l r) (g : Theory l A φ) (a : 0 < ‖flat u‖) (v : 0 < μ) :
    Pass l u μ ↔ Gap A μ := by
  obtain ⟨U,h⟩ := action g.products
  refine ⟨fun p => by_contra fun e => ?_,fun q => pass_of_gap s h g q _⟩
  obtain ⟨w,t⟩ := rational_excess s g v e
  exact t.not_ge (le_of_tendsto_of_tendsto' (read_limit s h g a _ 1)
    ((read_limit s h g a _ 0).const_mul _) (multiples h g p w))

omit [CompleteSpace E] in
theorem sharp (s : Scalar l r) (b : Survives l) (a : 0 < ‖flat u‖) (v : 0 < μ) :
    Pass l u μ ↔ μ ≤ Mass.gap l := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [criterion s g a v,g.gap μ v,threshold s b]

#print axioms leaves
#print axioms read_limit
#print axioms criterion
#print axioms sharp

end YMCS.Marked.InfiniteBox.Inertia.Offset
