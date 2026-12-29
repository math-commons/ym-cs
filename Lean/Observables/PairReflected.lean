import PairHigh

/-!
# Physical positions of any subset of the eight reflections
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

lemma index_inj (e : Fin q ≃ T × Fin m) : Function.Injective (index e) :=
  fun _ _ u => e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst u))
    (congrArg (@Prod.snd Vertex (Fin m)) u))

lemma reflected_tracks (h : Valid P) (f : Fin q → Vertex × Fin m) :
    Tracks (signedCopies P f) (signedTicks P f) := by
  intro j d
  have t := Shell.block_length BoxControl.shrinks (h.2 (f j).2 d)
  cases a : (f j).1 d
  · simpa only [signedCopies,signedTicks,a,Bool.false_eq_true,if_false,
      Int.cast_natCast] using t
  simpa only [signedCopies,signedTicks,a,if_true,Int.cast_sub,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,mul_sub,mul_neg,mul_one,sub_zero] using t.neg.sub BoxControl.shrinks

lemma faces_limit (l : ℕ) (h : Valid P) (e : Fin q ≃ T × Fin m) (u : 0 < n)
    (y : Clear (signedCopies P (index e)) (periods n n n)) :
    Tendsto (observation l P n n n T) BoxControl.fine
      (𝓝 (view l (signedCopies P (index e)) n n n)) := by
  have v : Tendsto (rectangle (arm u) (arm u) (arm u)) BoxControl.fine
      (approach thermalNode (periods n n n)) := rect_limit _ _ _ BoxControl.shrinks
  refine (placed_limit l y v (fun _ => rfl) (fun _ => rfl)
    (reflected_tracks h _)).congr fun w => ?_
  unfold observation
  rw [enumerate w l P.labels _ e]
  refine congrArg (Torus.moment w.a (beta 1 w.a) l w.ref (fun j => P.labels (e j).2)) ?_
  funext j k
  cases a : (e j).1.val k <;> simp [Board.site,nodes,signedTicks,index,a] <;> rfl

#print axioms index_inj
#print axioms reflected_tracks
#print axioms faces_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
