import StripCutWordRectMask
/-! Restriction of a spacetime gauge transformation to a slice, and invariance of both rectangular insertions in the signed expectation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

open Bridge.Chart
def changeField (G : Site N → SU) (U : Field N) : Field N :=
  fun e => G e.1 * U e * (G (Torus.step e.1 e.2))⁻¹

lemma links_change (e : (N 2).val = n+1) (G : Site N → SU) (U : Field N)
    (t : Fin (n+1)) :
    links e (changeField G U) t =
      Bridge.rotate src dst (fun x => G (point e (x,t))) (links e U t) := by
  funext a
  simp only [Plane.links,changeField,Bridge.rotate,src,dst,point_space]

theorem invariant_field {d m n : ℕ} (e : (N 2).val = span d m n + 1)
    (G : Site N → SU) (U : Field N) (x : Base N) (a b : ℕ) :
    (fieldWord e (fun _ => mask x a b) (fun _ => mask x a b)).f (changeField G U) =
    (fieldWord e (fun _ => mask x a b) (fun _ => mask x a b)).f U := by
  simp only [positions,links_change,invariant]

def probe (A B a b : ℕ) : Word A B 0 := fun _ => mask (N := dim 1 A B) (0,0) a b

theorem invariant_probe (A B a b m n : ℕ)
    (G : Site (dim (size 0 (m+1) (n+1)) A B) → SU)
    (U : Field (dim (size 0 (m+1) (n+1)) A B)) :
    (wordMask (probe A B a b) (probe A B a b) m n).f (changeField G U) =
    (wordMask (probe A B a b) (probe A B a b) m n).f U :=
  by
    simp only [wordMask,positions,links_change]
    apply congrArg₂ (· * ·)
    all_goals
      apply prod_congr rfl
      intro i _
      exact invariant (N := dim 1 A B) _ (0,0) a b _

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
