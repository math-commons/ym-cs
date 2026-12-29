import PairDecay

/-!
# An elementary reflected pair at a fixed transverse offset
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

def siteWord (p : Label) (t : ℝ) := atom p ![1,1,t]

lemma site_valid (p : Label) (v : 0 < τ) : Valid (siteWord p τ) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ j => ?_⟩
  fin_cases j <;> first | exact one_pos | exact v

lemma site_room (p : Label) (v : 0 < τ) (h : 1 < (n:ℝ)/3) (q : τ < (n:ℝ)/3) :
    Room (siteWord p τ) n := by
  have t : (0:ℝ) < n := by linarith
  refine ⟨by exact_mod_cast t,fun i j => ⟨(site_valid p v).2 i j,?_⟩⟩
  fin_cases j <;> first | exact h | exact q

lemma site_shift (p : Label) (τ : ℝ) :
    pair (siteWord p τ) (siteWord p τ) = shift (upright p τ) ![1,1,0] := by
  unfold siteWord Elementary.upright pair shift
  congr 1
  funext i j
  induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Function.comp_apply] <;>
    fin_cases j <;> simp [atom,clock,negateTime]

lemma site_mean (g : Theory l L φ) (p : Label) (e : parity 2 p = 1) (v : 0 < τ) :
    ‖InfiniteBox.gram l (siteWord p τ) (siteWord p τ)‖ = (plane l (upright p τ)).re := by
  have b := Elementary.atom_upper p (u:=clock τ) v
  have y : InfiniteBox.sign (siteWord p τ) = 1 := by simp [InfiniteBox.sign,siteWord,atom,e]
  have t := Elementary.signed_self g p v
  rw [e,one_mul] at t
  rw [InfiniteBox.gram,y,one_mul,site_shift,← plane_translate l (P:=Elementary.upright p τ) (pair_inj b b),t,
    ← Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

#print axioms site_valid
#print axioms site_room
#print axioms site_shift
#print axioms site_mean

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
