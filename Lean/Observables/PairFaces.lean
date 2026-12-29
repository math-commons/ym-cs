import PairReflected

/-!
# A sharp plane bound for every subset of an octet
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

open Space (joined axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

theorem face_bound (u : Stable l E n) (s : Scalar l r) (h : Valid P) (g : Room P (2*n))
    (p : 0 ≤ H) (v : Full l P (2*n) (2*n) (2*n) H) (e : Fin q ≃ T × Fin m) :
    ‖plane l (signedCopies P (index e))‖ ≤ (exp (6*E n)*H)^T.card := by
  have w := signed_injective h (index_inj e)
  have t : Tendsto (fun k : ℕ => 2*(2^k*n)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide))
    exact (Nat.le_mul_of_pos_right _ u.pos).trans (by omega)
  refine le_of_tendsto ((cube_limit s w).comp t).norm ?_
  filter_upwards [t.eventually (large_clear w)] with k f
  have b : 2*n ≤ 2*(2^k*n) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by positivity))
  have a := g.mono b
  haveI := BoxControl.fine_live
  exact le_of_tendsto (faces_limit l h e a.1 f).norm
    ((u.bound g p v k).read a a a (by positivity) T)

theorem faces (u : Stable l E n) (s : Scalar l r) (h : Valid P) (g : Room P (2*n))
    (e : Fin q ≃ T × Fin m) :
    ‖plane l (signedCopies P (index e))‖ ≤ (exp (6*E n)*√(cap l P (2*n)))^T.card := by
  have a : Tendsto id (𝓝[>] (√(cap l P (2*n)))) (𝓝 (√(cap l P (2*n)))) := nhdsWithin_le_nhds
  refine ge_of_tendsto ((a.const_mul (exp (6*E n))).pow T.card) ?_
  filter_upwards [self_mem_nhdsWithin] with x p
  exact face_bound u s h g ((Real.sqrt_nonneg _).trans (le_of_lt p)) (below h g p) e

#print axioms face_bound
#print axioms faces

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
