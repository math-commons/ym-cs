import FourStripBlend

/-!
# The normalized crossing test for finite word lists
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

variable {J K : Tests a b r m}

lemma early_contract (e : v = r+1+s) (β : ℝ) (l : ℕ) (M : Grid m)
    (h : ∀ i, Continuous (J i)) (i j : Fin m) :
    prob β l (earlyPart e (total (M i) J)) (earlyPart e (total (M j) J)) =
    simple M (fun a b => prob β l (earlyPart e (J a)) (earlyPart e (J b))) i j :=
  combine_prob β l (early_total ..) (early_total ..)
    (fun _ => CrossTrace.early_cont (h _)) (fun _ => CrossTrace.early_cont (h _))

lemma late_contract (o : t = n+1+r) (β : ℝ) (l : ℕ) (M : Grid m)
    (h : ∀ i, Continuous (J i)) (i j : Fin m) :
    prob β l (latePart o (total (M i) J)) (latePart o (total (M j) J)) =
    simple M (fun a b => prob β l (latePart o (J a)) (latePart o (J b))) i j :=
  combine_prob β l (late_total ..) (late_total ..)
    (fun _ => CrossTrace.late_cont (h _)) (fun _ => CrossTrace.late_cont (h _))

def joint (β : ℝ) (l : ℕ) (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (J K : Tests a b r m) (i j : Idx m) :=
  prob β l (CrossTrace.duo e o q (K i.2) (J i.1)) (CrossTrace.duo e o q (J j.1) (K j.2))

lemma joint_contract (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (β : ℝ) (l : ℕ) (M : Grid m)
    (h : ∀ i, Continuous (J i)) (k : ∀ i, Continuous (K i)) (i j : Fin m) :
    prob β l (CrossTrace.duo e o q (total (M j) K) (total (M i) J))
      (CrossTrace.duo e o q (total (M i) J) (total (M j) K)) =
    block M (joint β l e o q J K) i j :=
  combine_prob β l (duo_flip ..) (duo_total ..)
    (fun _ => CrossTrace.duo_cont (k _) (h _)) (fun _ => CrossTrace.duo_cont (h _) (k _))

set_option maxHeartbeats 800000 in
theorem estimate (p : 0 ≤ β) (l : ℕ)
    (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v) (M : Grid m)
    (h : ∀ i, Continuous (J i)) (k : ∀ i, Continuous (K i)) :
    Test M (Padding.factor β l a b v t u) (joint β l e o q J K)
      (fun i j => prob β l (earlyPart e (J i)) (earlyPart e (J j)))
      (fun i j => prob β l (latePart o (J i)) (latePart o (J j)))
      (fun i j => prob β l (earlyPart e (K i)) (earlyPart e (K j)))
      (fun i j => prob β l (latePart o (K i)) (latePart o (K j))) := by
  have z := CrossTrace.estimate p l e o q (X:=fun i => total (M i) J)
    (Y:=fun i => total (M i) K) (fun _ => blend_cont J h _) (fun _ => blend_cont K k _)
  unfold CrossTrace.comparison at z
  simp_rw [joint_contract e o q β l M h k,early_contract e β l M h,late_contract o β l M h,
    early_contract e β l M k,late_contract o β l M k] at z
  exact z

#print axioms early_contract
#print axioms late_contract
#print axioms joint_contract
#print axioms estimate

end YMCS.Marked.InfiniteBox.FourStrip
