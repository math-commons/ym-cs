import BoxPositivePair

/-!
# Positive forms with words of different lengths and arbitrary clover labels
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

def entry (w : Mesh 1) (l : ℕ) (P : Plan m) (x : Fin m → Site N) (U : Field N) :=
  ∏ j, Q w.a (beta 1 w.a) l w.ref (P.labels j) (x j) U

def sign (D : Plan n) : ℂ := ∏ j, parity 2 (D.labels j)

lemma entry_cont (w : Mesh 1) (l : ℕ) (P : Plan m) (x : Fin m → Site N) :
    Continuous (entry w l P x) :=
  continuous_finsetProd _ fun _ _ => ((Y_continuous ..).sub continuous_const).div_const _

lemma entry_early (e : Cut N r) (g : ∀ j, margin r 2 (x j))
    (w : Mesh 1) (l : ℕ) (P : Plan m) (U : Field N) :
    entry w l P x (LinkRP.fill (early e U)) = entry w l P x U := by
  exact prod_congr rfl fun j _ => by simp only [Q,Torus.Y,clover,leaf_same e U (g j)]

lemma entry_star (w : Mesh 1) (l : ℕ) (P : Plan m) (x : Fin m → Site N) (U : Field N) :
    conj (entry w l P x (reflectField U)) = sign P * entry w l P (reflectSite ∘ x) U := by
  simp only [entry,sign,map_prod,flipped,prod_mul_distrib,Function.comp_apply]

def matrixEntry (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m) (D : Plan n) :=
  sign D * placed G l (pair P D) (doubled (round P) (round D)) w

lemma matrix_eval (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m) (D : Plan n) :
    matrixEntry G l w P D =
      expectation (beta 1 w.a) l (fun U =>
        entry w l P (lattice (G w).sides (round P) w) U *
        (sign D * entry w l D (reflectSite ∘ lattice (G w).sides (round D) w) U)) := by
  unfold matrixEntry placed Torus.moment
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  rw [mul_left_comm (entry ..) (sign D),Fin.prod_univ_add]
  refine congrArg (sign D * ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun j _ => by simp [pair,doubled];rfl
  refine prod_congr rfl fun j _ => ?_
  have e := mirror_lattice (G w).sides (round P) (round D) w j
  simp only [pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref (D.labels j) x U) e

variable {ι : Type} [Fintype ι] {s : ι → ℕ}

lemma matrix_positive (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1)
    (e : Cut (G w).sides r) (W : ∀ i, Plan (s i))
    (h : ∀ i j, margin r 2 (lattice (G w).sides (round (W i)) w j)) :
    formPositive (fun i j => matrixEntry G l w (W i) (W j)) := by
  simp only [matrix_eval]
  exact link_form e (held w) l _ _ (fun _ => entry_cont ..)
    (fun _ => continuous_const.mul (entry_cont ..))
    (fun i => entry_early e (h i) w l (W i)) (fun _ _ => entry_star ..)


lemma positive_limit {α : Type*} {F : Filter α} [F.NeBot]
    {A : α → ι → ι → ℂ} {B : ι → ι → ℂ}
    (h : ∀ᶠ a in F, formPositive (A a))
    (t : ∀ i j, Tendsto (fun a => A a i j) F (𝓝 (B i j))) : formPositive B := by
  intro c
  exact ge_of_tendsto
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (t i j).const_mul (c i * conj (c j))) (h.mono fun a u => u c)

#print axioms entry_cont
#print axioms entry_early
#print axioms entry_star
#print axioms matrix_eval
#print axioms matrix_positive
#print axioms positive_limit

end YMCS.Marked.InfiniteBox
