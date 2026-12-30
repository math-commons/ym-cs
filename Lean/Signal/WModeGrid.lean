import WModeFinite
import WOffsetCost
/-! The actual centered signed square kernel and its finite Fourier coefficients. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {β θ c : ℝ} {a : ℕ} {t u : ℤ}

def kernel (N : Shape) (β : ℝ) (k a : ℕ) (u : ℤ) : Plane.Base N → ℂ :=
  spatial β k a u

def diff (N : Shape) (β : ℝ) (k a : ℕ) (t u : ℤ) :=
  (kernel N β k a t - kernel N β k a u)

def signal (N : Shape) (β : ℝ) (k a : ℕ) (t : ℤ) (F : Area → ℂ) :=
  stencil (weights N F) (weights N F) (fun x y => kernel N β k a t (x-y))

lemma self_response (m : Index) :
    signal N β k a t (wave m) = coefficient (kernel N β k a t) (character N m) :=
  mode_diagonal (kernel N β k a t) (character N m)

lemma diff_frequency (m : Index) :
    coefficient (diff N β k a t u) (character N m) =
      signal N β k a t (wave m) - signal N β k a u (wave m) := by
  rw [self_response,self_response,coefficient,coefficient,coefficient]
  simp only [diff,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]

lemma diff_contrast (F : Area → ℂ) :
    signal N β k a t (contrast F) - signal N β k a u (contrast F) =
      against (diff N β k a t u) (weights N (contrast F)) F := by
  rw [signal,signal,stencil_sub]
  rfl

lemma bounded (d : Priced N β k a θ) (l : 0 < c) (w : inter (N 2).val c t) (v : Plane.Base N) :
    ‖kernel N β k a t v‖ ≤ modulus θ c + 1 := by
  let C := fun i : ℕ => if i=0 then atPlace v a else boxSquare N a
  have A : C 0 = atPlace v a := rfl
  have D : C 1 = boxSquare N a := rfl
  obtain ⟨i,j⟩ := w.bounds (N 2).pos l
  refine (norm_sub_le _ (1:ℂ)).trans (add_le_add ?_ norm_one.le)
  have z := d.cool.bounded l w
  apply mixed_abs (D:=C) (p:=0) (q:=1) d.box d.inv _ _ i.le j
  · rw [A,normAt_placed d.box d.inv]
    exact z
  · rw [D];exact z
  · rw [A,placed_mean];exact d.live
  · rw [D];exact d.live

lemma real_power (d : Priced N β k a θ) (l : 0 < c) (w : inter (N 2).val c t) (m : Index) :
    0 ≤ signal N β k a t (wave m) := by
  obtain ⟨i,j⟩ := w.bounds (N 2).pos l
  exact square_positive d.box d.inv d.live i.le j (weights N (wave m))

#print axioms real_power
#print axioms diff_frequency

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
