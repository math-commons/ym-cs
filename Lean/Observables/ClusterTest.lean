import ClusterTrials

/-!
# One connected ratio tests uniqueness, the rate and all product pairs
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

open Mass

theorem Ratio.fades (s : Scalar l r) (a : Ratio l μ) (v : 0 < μ) : Cylinder.Fades l := by
  obtain ⟨_,_,B,i,m,c,G,ψ,g⟩ := construct s
  intro x
  have t : Tendsto (fun n : ℕ => exp (-(n:ℝ)*μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,neg_mul,mul_comm μ] using
      (Cylinder.exp_fades v 1).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (t.pow 2).mul_const (centered l x 0)
  rw [zero_pow (by decide),zero_mul] at h
  apply squeeze_zero _ _ h
  · intro n
    rw [Cylinder.fluctuation_eq,← center_eq g]
    exact center_nn g x n
  intro n
  rw [Cylinder.fluctuation_eq,← center_eq g]
  exact a.iterate s x n

lemma slope_le_center (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    slope l x n ≤ centered l x n := by
  have b := center_nn g x (n+1)
  unfold centered at *
  rw [show n+1+(n+1) = n+n+2 by omega] at b
  unfold Mass.slope
  linarith only [b]

theorem Ratio.decay (s : Scalar l r) (a : Ratio l μ) : Decay l μ := by
  obtain ⟨_,_,B,i,m,c,G,ψ,g⟩ := construct s
  apply Sparse.decay s
  intro w
  refine ⟨max (centered l (word w) 0) 1,one_pos.trans_le (le_max_right _ _),?_⟩
  exact Frequently.of_forall fun n => (slope_le_center g _ n).trans
    ((a.iterate s _ n).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))

theorem ratio_iff (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    Ratio l μ ↔ UniqueVacuum A φ ∧ Gap A μ := by
  refine ⟨fun a => ⟨(a.fades s v).unique g,(g.gap μ v).mpr (a.decay s)⟩,?_⟩
  rintro ⟨u,d⟩ w
  have b : excited A (removeMean φ (word w)) := by
    intro y e
    obtain ⟨c,rfl⟩ := u y e
    rw [inner_smul_left,g.centered,mul_zero]
  rw [center_norm g,center_norm g,Nat.cast_zero,A.start,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa using d _ b (1:ℝ≥0)

theorem ratio_product (s : Scalar l r) (v : 0 < μ) : Ratio l μ ↔ ProductLaw l μ := by
  obtain ⟨_,_,B,i,m,c,G,ψ,g⟩ := construct s
  rw [connected_iff s g v,ratio_iff s g v]

theorem Ratio.time_first (s : Scalar l r) (a : Ratio l μ) (v : 0 < μ) : Cylinder.Iterates l :=
  (a.fades s v).order s

#print axioms Ratio.fades
#print axioms slope_le_center
#print axioms Ratio.decay
#print axioms ratio_iff
#print axioms ratio_product
#print axioms Ratio.time_first

end YMCS.Marked.InfiniteBox.Space
