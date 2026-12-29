import FourStripTest

/-!
# Linearity of the early, late and double probes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}
variable {W Z : Fin m → StateWord} {M : Grid m}

variable {A B : Tests a b r m}

lemma start_cont (a b r : ℕ) :
    Continuous (start (a:=a) (b:=b) (r:=r)) := by
  unfold start early Strip.left Strip.openAt slices Plane.links Plane.line
  fun_prop

lemma combine_prob {f g : Probe a b r} {X Y : ι → Probe a b r}
    {z y : ι → ℂ} (β : ℝ) (l : ℕ)
    (h : f = total z X) (k : g = total y Y)
    (p : ∀ i, Continuous (X i)) (q : ∀ i, Continuous (Y i)) :
    prob β l f g = contract z y (fun i j => prob β l (X i) (Y j)) := by
  subst f g
  have t := combine (F:=fun i => X i ∘ start) (G:=fun i => Y i ∘ start) (z:=z) (y:=y)
    (f:=total z X) (g:=total y Y) β l (fun _ => rfl) (fun _ => rfl)
    (fun i => (p i).comp (start_cont ..)) (fun i => (q i).comp (start_cont ..))
  refine t.trans (congrArg (contract z y) (funext fun i => funext fun j => ?_))
  exact (CrossTrace.identify β l (fun _ => rfl) (fun _ => rfl)).symm

lemma early_total (A : Tests a b r m) (z : Fin m → ℂ) (e : v = r+1+s) :
    earlyPart e (total z A) = total z (fun i => earlyPart e (A i)) := by
  funext U
  simp [earlyPart,CrossTrace.join,total]

lemma late_total (A : Tests a b r m) (z : Fin m → ℂ) (o : t = n+1+r) :
    latePart o (total z A) = total z (fun i => latePart o (A i)) := by
  funext U
  simp [latePart,CrossTrace.join,total]

lemma duo_total (M : Grid m) (A B : Tests a b r m) (e : v = r+1+s) (o : t = n+1+r)
    (q : u = t+1+v) (i j : Fin m) :
    duo e o q (total (M i) A) (total (M j) B) =
    total (coeff M i j) (fun p => duo e o q (A p.1) (B p.2)) := by
  funext U
  simp only [CrossTrace.duo,early_total,late_total,CrossTrace.join,total,coeff,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma duo_flip (M : Grid m) (A B : Tests a b r m) (e : v = r+1+s) (o : t = n+1+r)
    (q : u = t+1+v) (i j : Fin m) :
    duo e o q (total (M j) B) (total (M i) A) =
    total (coeff M i j) (fun p => duo e o q (B p.2) (A p.1)) := by
  rw [duo_total]
  funext U
  simp only [total,coeff,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms start_cont
#print axioms combine_prob
#print axioms early_total
#print axioms late_total
#print axioms duo_total
#print axioms duo_flip

end YMCS.Marked.InfiniteBox.FourStrip
