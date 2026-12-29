import InertiaLimit

/-!
# Spatial rows of clover trials separate in every off-diagonal entry
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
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

def offsetAt (n : ℕ) (i : Fin m) : Period := axis 0 ((i.val:ℝ)*n)

def row (m : ℕ) (x : StateWord) (n : ℕ) := fun i : Fin m => travel x (offsetAt n i)

lemma escape_pair {i j : Fin m} (d : i ≠ j) :
    Tendsto (fun n : ℕ => ‖flat (offsetAt n i - offsetAt n j)‖) atTop atTop := by
  have p : (i.val:ℝ) ≠ j.val := by exact_mod_cast (fun e => d (Fin.ext e) : i.val ≠ j.val)
  refine tendsto_atTop_mono (fun n => ?_)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (abs_pos.mpr (sub_ne_zero.mpr p)))
  have e := norm_le_pi_norm (flat (offsetAt n i - offsetAt n j)) (0:Axis)
  simpa [Space.flat,offsetAt,axis,← sub_mul,abs_mul] using e

lemma relative (h : Action φ U) (g : Theory l A φ) (u v : Period) (x : E) :
    ⟪U v x,U u x⟫_ℂ = ⟪x,U (u-v) x⟫_ℂ := by
  rw [← h.inner g.products v x,← h.add g.products,add_sub_cancel]

lemma row_entry (h : Action φ U) (g : Theory l A φ) (x : StateWord)
    (n j : ℕ) (i k : Fin m) :
    atShift l (row m x n) j i k =
      ⟪U (offsetAt n k) (A.T j (φ x)),U (offsetAt n i) (A.T j (φ x))⟫_ℂ := by
  rw [atShift,← g.products.inner,← g.shifts.2,← g.shifts.2,h.time g,h.time g,h.2,h.2]
  rfl

theorem row_limit [CompleteSpace E] (s : Scalar l r) (h : Action φ U) (g : Theory l A φ)
    (x : StateWord) (j : ℕ) (i k : Fin m) :
    Tendsto (fun n => atShift l (row m x n) j i k) atTop
      (𝓝 (spread m (weight A (φ x) j) (vacuumPart A (φ x)) i k)) := by
  simp only [row_entry h g]
  by_cases d : i = k
  · subst k
    simp only [h.inner g.products,spread,if_true,inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow,weight_split A]
    simp
  simp only [relative h g,spread,if_neg d,zero_add]
  have e := mixing s h g (γ:=fun n => offsetAt n i-offsetAt n k) (escape_pair d)
    (A.T j (φ x)) (A.T j (φ x))
  rw [entry_proj] at e
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  exact e

#print axioms escape_pair
#print axioms relative
#print axioms row_entry
#print axioms row_limit

end YMCS.Marked.InfiniteBox.Inertia
