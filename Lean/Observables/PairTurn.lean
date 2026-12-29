import PairFootprint

/-!
# Contraction along a turned axis bounds the large distance plateau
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

def rectangleValue (l : ℕ) (p : Label) (t R : ℝ) :=
  ‖plane l (pair (strip p t R) (strip p t R))‖

lemma turned (g : Theory l L φ) (p : Label) (a : 0 < τ) (b : 0 < u) :
    rectangleValue l p τ u = ‖φ (word (across p τ u))‖^2 := by
  have v := across_upper p a b
  have f := (across_rel p τ u).symm.valid (pair_inj v v)
  have k : Function.Injective (pair (strip p τ u) (strip p τ u)).pos :=
    fun _ _ e => f (funext fun i => congrFun e (cyc i))
  rw [rectangleValue,← Elementary.rotate_plane l k,(across_rel ..).view f l,
    word,dif_pos v,Elementary.norm_point g]

lemma plateau_bound (g : Theory l L φ) (p : Label) (a : 0 < τ) (b : 1 ≤ u) :
    rectangleValue l p τ u ≤ rectangleValue l p τ 1 := by
  have j := one_pos.trans_le b
  rw [turned g p a j,turned g p a one_pos]
  let t : ℝ≥0 := ⟨u-1,sub_nonneg.mpr b⟩
  have y : advance (word (across p τ 1)) t = word (across p τ u) := by
    rw [word,dif_pos (across_upper p a one_pos),word,dif_pos (across_upper p a j)]
    have e : move (across p τ 1) t = across p τ u := by
      rw [across_advance,show 1+(t:ℝ) = u by change 1+(u-1)=u;ring]
    simp only [advance,StateWord.mk.injEq]
    exact ⟨trivial,heq_of_eq e⟩
  rw [← y,← g.shifts.2]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.contract _ _) _

theorem rectangle_bound (u : Stable l E n) (s : Scalar l r) (p : Label)
    (a : 0 < τ) (h : Room (siteWord p τ) (2*n)) :
    rectangleValue l p τ 1 ≤ (exp (12*E n)*cap l (siteWord p τ) (2*n))^2 := by
  have b := faces u s (site_valid p a) h squareIndex
  rw [floor_eq,show floorSet.card = 2*2 from floor_size,pow_mul,mul_pow,
    Real.sq_sqrt (cap_nn ..),← exp_nat_mul,show (2:ℕ)*(6*E n) = 12*E n by push_cast;ring] at b
  exact b

#print axioms turned
#print axioms plateau_bound
#print axioms rectangle_bound

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
