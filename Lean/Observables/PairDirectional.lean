import PairGrid

/-!
# The two-pair plateau is the same in every direction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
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
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

def reflected (x : StateWord) := pair x.data x.data

lemma copies (x : StateWord) :
    ∀ᶠ v in atTop, Rel (reflected (merge x x v)) (duplicate (reflected x) 0 v) := by
  filter_upwards [Multiples.merge_rel x x] with v h
  have y := FourStrip.spatial_cut (t:=0) h h
  simp only [move_zero] at y
  exact y

lemma separated_limit (s : Scalar l r) (g : Theory l L φ) (x : StateWord) :
    Tendsto (fun v => ‖plane l (duplicate (reflected x) 0 v)‖) atTop
      (𝓝 (‖profile L φ x x‖^2)) := by
  have e := (Multiples.merge_limit s g x x x x).norm
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm] at e
  refine e.congr' ?_
  filter_upwards [copies x] with v h
  rw [Elementary.norm_point g]
  exact congrArg norm (h.view (pair_inj (merge x x v).upper (merge x x v).upper) l)

theorem any_axis (s : Scalar l r) (g : Theory l L φ) (x : StateWord) (j : Axis) :
    Tendsto (fun v => ‖plane l (duplicate (reflected x) j v)‖) atTop
      (𝓝 (‖profile L φ x x‖^2)) := by
  obtain ⟨W,a⟩ := Space.action g.products
  obtain ⟨_,_,v,b⟩ := scalar_gap s
  have h : Function.Injective (reflected x).pos := pair_inj x.upper x.upper
  obtain ⟨Z,t⟩ := Space.common_tail s a g v (b g) h h
  have w (i : Axis) := ((t i).limit (γ:=axis i) v (by simp only [Space.axial];exact tendsto_id)).norm
  rw [tendsto_nhds_unique (separated_limit s g x) (w 0)]
  exact w j

#print axioms copies
#print axioms separated_limit
#print axioms any_axis

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
