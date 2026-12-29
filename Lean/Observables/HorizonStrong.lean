import HorizonDense

/-!
# Strong continuity in the two spatial directions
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

lemma continuous_pair (x y : StateWord) :
    Continuous (fun u => (pair (shift x.data (flat u)) y.data).pos) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  induction i using Fin.addCases
  · simp only [pair,shift,Fin.append_left,flat]
    split <;> fun_prop
  simp only [pair,Fin.append_right]
  exact continuous_const

lemma continuous_entry (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (x y : StateWord) : Continuous (fun u => ⟪φ y,U u (φ x)⟫_ℂ) := by
  simp only [h.2,g.products.inner,kernel,gram]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun u => ?_)
  exact (plane_continuous s (pair x.data y.data).labels
    (pair_inj (travel x u).upper y.upper)).tendsto.comp
      ((continuous_pair x y).continuousAt (x:=u)).tendsto

lemma continuous_word (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (x : StateWord) : Continuous (fun u => U u (φ x)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have k := (continuous_entry s h g x (travel x u)).continuousAt (x:=u)
  rw [← h.2 u x] at k
  have t : ContinuousAt (fun v => ‖φ x‖^2 -
      2*(⟪U u (φ x),U v (φ x)⟫_ℂ).re+‖φ x‖^2) u :=
    (continuousAt_const.sub (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp k))).add
      continuousAt_const
  have j : ContinuousAt (fun v => ‖U u (φ x)-U v (φ x)‖^2) u := by
    simp only [norm_sub_sq (𝕜:=ℂ),h.norm g.products]
    exact t
  have b := j.sqrt.tendsto
  simp only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_zero] at b
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (b.congr fun _ => norm_sub_rev _ _)

theorem Action.strong (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (x : E) : Continuous (fun u => U u x) := by
  refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have a := extend_zero (D:=fun v y => U v y - U u y) (J:=𝓝 u) g.products
    (fun i y z => by simp only [map_add];abel) (fun i c y => by simp [smul_sub])
    (by norm_num : (0:ℝ) < 2) (fun v y => (norm_sub_le _ _).trans
      (by rw [h.norm g.products,h.norm g.products,two_mul])) (fun w => ?_) x
  · simpa using a.norm
  have b := (continuous_word s h g w).continuousAt (x:=u)
  simpa only [sub_self] using b.tendsto.sub_const (U u (φ w))

#print axioms continuous_pair
#print axioms continuous_entry
#print axioms continuous_word
#print axioms Action.strong

end YMCS.Marked.InfiniteBox.Space
