import BoxStateSpace

/-!
# Translation identities for reflected matrix elements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {t₀ t₁ b₀ R₀ : ℝ}

def clock (t : ℝ) (i : Axis) := if i=2 then t else 0
def move (P : Plan m) (t : ℝ) := shift P (clock t)

lemma move_add (P : Plan m) (u v : ℝ) : move (move P u) v = move P (u+v) := by
  unfold move shift
  congr 1
  funext j i
  dsimp only [clock]
  split <;> ring

lemma move_zero (P : Plan m) : move P 0 = P := by simp [move,shift,clock]

lemma Upper.move_upper (h : Upper P) (t : ℝ) (a : 0 ≤ t) : Upper (move P t) :=
  ⟨fun _ _ e => h.1 (funext fun i => add_right_cancel (congrFun e i)),
    fun j => by simpa [move,shift,clock] using add_pos_of_pos_of_nonneg (h.2 j) a⟩

lemma balance (P : Plan m) (D : Plan n) (u v t : ℝ) :
    shift (pair (move P u) (move D v)) (clock t) =
      pair (move P (u+t)) (move D (v-t)) := by
  unfold pair move shift
  congr 1
  funext j i
  induction j using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,
    Function.comp_apply,negateTime,clock] <;> split <;> ring

lemma periodic (l : ℕ) {Q : Plan m} (h : Clear P L) (g : Clear Q L)
    (w : P.labels = Q.labels) (b : Fin m → Axis → ℤ)
    (e : ∀ j i, Q.pos j i = P.pos j i + (b j i:ℝ)*L i) :
    physical l P L = physical l Q L := by
  haveI := BoxControl.fine_live
  obtain ⟨G,t,q,r⟩ := shapes h.1
  let Y : Coordinates m := fun w j i => round P w j i + b j i * ((G w).sides i).val
  have u : Tracks Q Y := by
    intro j i
    have a := tendsto_pi_nhds.mp (tendsto_comap_iff.mp t).snd_nhds i
    change Tendsto (fun w => (G w).a * (((G w).sides i).val:ℝ)) _ (𝓝 (L i)) at a
    simp only [q] at a
    rw [e]
    refine ((round_tracks P j i).add (a.const_mul (b j i:ℝ))).congr fun w => ?_
    simp only [Y,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  refine tendsto_nhds_unique ((placed_limit l h t q r (round_tracks P)).congr fun u => ?_)
    (placed_limit l g t q r u)
  simp only [placed,w,Y,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    mul_zero,add_zero]

def sides (R : ℝ) : Period := fun _ => 2*R

def torus (l : ℕ) (P : Plan m) (R t : ℝ) :=
  (sign P * physical l (pair (move P t) (move P t)) (sides R)).re

#print axioms move_add
#print axioms move_zero
#print axioms Upper.move_upper
#print axioms balance
#print axioms periodic

end YMCS.Marked.InfiniteBox
