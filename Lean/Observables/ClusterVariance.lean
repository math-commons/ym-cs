import ClusterFactor
import LateOrder

/-!
# Connected diagonal entries are centered word norms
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

def centered (l : ℕ) (x : StateWord) (n : ℕ) := response l x (n+n) - ‖plane l x.data‖^2

lemma center_eq (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    centered l x n = varianceAt l (advance x n) := by
  have e : plane l (advance x n).data = plane l x.data :=
    (plane_translate l x.upper.1 (clock (n:ℝ≥0))).symm
  rw [centered,Mass.even_norm g,varianceAt,Cylinder.plane_mean,e,
    ← g.products.inner,← g.shifts.2,← RCLike.re_to_complex,inner_self_eq_norm_sq]

lemma center_norm (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    centered l x n = ‖A.T n (removeMean φ x)‖^2 := by
  rw [center_eq g,g.variance_eq,Cylinder.centered_advance g]

lemma center_nn (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    0 ≤ centered l x n := by rw [center_norm g]; positivity

lemma center_shift (g : Theory l A φ) (x : StateWord) (i j : ℕ) :
    centered l (advance x i) j = centered l x (i+j) := by
  rw [center_norm g,center_norm g,Cylinder.centered_advance g,Nat.cast_add,
    add_comm (i:ℝ≥0),A.law]

lemma central_entry (g : Theory l A φ) (x : StateWord) (n : ℕ) :
    centered l x n = (InfiniteBox.sign x.data *
      (corr l x.data (reflect x.data) (clock ((n:ℝ)+n)) -
        plane l x.data * plane l (reflect x.data))).re := by
  have a := g.centered_kernel x x ((n:ℝ≥0)+n)
  rw [A.law,← A.symm,inner_self_eq_norm_sq_to_K,
    Cylinder.plane_mean,mirror_mean] at a
  rw [center_norm g]
  have e := temporal_entry g x x ((n:ℝ≥0)+n)
  rw [g.shifts.2,g.products.inner,NNReal.coe_add,NNReal.coe_natCast] at e
  rw [e,mul_left_comm (plane l x.data),← mul_sub] at a
  rw [← a,← RCLike.ofReal_pow]
  rfl

#print axioms center_eq
#print axioms center_norm
#print axioms center_nn
#print axioms center_shift
#print axioms central_entry

end YMCS.Marked.InfiniteBox.Space
