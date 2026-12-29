import ChoiceMesh

/-!
# Linear combinations on two tori with the same spatial periods
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

def reading (l : ℕ) (X Y T : ℝ) (x : StateWord) := Cylinder.torus l X Y x.data T

def room (R : Fin m → StateWord) (X Y T : ℝ) :=
  (∀ i, Clear (R i).data (cell T X Y)) ∧
    ∀ i j, Clear (pair (R i).data (R j).data) (cell T X Y)

lemma reading_limit (A B D : Beam) (l : ℕ) (c : Fin m → ℂ)
    (h : ∀ i, Clear (R i).data (cell D.size A.size B.size)) :
    Tendsto (fun w => sumAt c R (readBox (rectangle D A B) l w)) BoxControl.fine
      (𝓝 (sumAt c R (reading l A.size B.size D.size))) :=
  sum_limit c (fun i => raw_limit A B D l (R i).data (h i))

theorem fixed (f : Replicas.Profile l Z₀) (A B : Beam)
    (h : ∀ i, Cylinder.Fits (R i).data n) (q : 0 < n) (p : 0 < u)
    (g : room R A.size B.size (length n))
    (k : room R A.size B.size (length n+u)) (c : Fin m → ℂ) :
    ‖sumAt c R (reading l A.size B.size (length n+u)) -
      sumAt c R (reading l A.size B.size (length n))‖^2 ≤
      testAt c R (readPair l (cell (length n) A.size B.size)) *
      LengthChange.factor Z₀ A.size B.size (length n) (length n+u+u) := by
  haveI := BoxControl.fine_live
  exact le_of_tendsto_of_tendsto
    (((reading_limit A B (longer q p) l c k.1).sub (reading_limit A B (arm q) l c g.1)).norm.pow 2)
    ((pair_limit A B (arm q) l c g.2).mul (limit_price f A B q p)) (mesh A B l c h q p)

theorem two (f : Replicas.Profile l Z₀)
    (h : ∀ i, Cylinder.Fits (R i).data (3*n)) (q : 0 < n)
    (x : 0 < X) (y : 0 < Y) (p : 2*(n:ℝ) ≤ T)
    (g : room R X Y (2*n)) (k : room R X Y T) (c : Fin m → ℂ) :
    ‖sumAt c R (reading l X Y T) - sumAt c R (reading l X Y (2*n))‖^2 ≤
      testAt c R (readPair l (cell (2*n) X Y)) * LengthChange.factor Z₀ X Y (2*n) (T+(T-2*n)) := by
  have z := fun {u : ℝ} => fixed f (spatial x) (spatial y) h (by omega) (u:=u)
  rw [Cylinder.anchor] at z
  rcases p.eq_or_lt with e|e
  · subst T
    rw [sub_self,norm_zero,zero_pow (by decide),sub_self,add_zero,
      BoxControl.ratio_identity _ _ _ _ _ 0,add_self_div_two,← sq,
      div_self (by unfold LimitRank.Z;positivity),sub_self,mul_zero]
  have j := z (sub_pos.mpr e) g
  rw [add_sub_cancel] at j
  exact j k c

#print axioms reading_limit
#print axioms fixed
#print axioms two

end YMCS.Marked.InfiniteBox.Choice
