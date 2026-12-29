import BroadRates

/-!
# Alternating copies of a complex local observable with arbitrary cell widths
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



def Local (r : ℕ) (d : Axis) (f : Input → ℂ) :=
  ∀ U V : Input, (∀ (x : Chart.Index) (i : Axis),
    x d ≤ r → (i = d → x d < r) → U (x,i) = V (x,i)) → f U = f V

def tile (r : ℕ) (d : Axis) (k : ℕ) (f : Input → ℂ) (U : Input) :=
  ∏ j ∈ range k, f (view r j false d U) * conj (f (view r j true d U))

lemma tile_cont (a : Continuous f) (r : ℕ) (d : Axis) (k : ℕ) :
    Continuous (tile r d k f) := by
  unfold tile
  exact continuous_finsetProd _ fun i _ => (a.comp (view_cont ..)).mul
    (Complex.continuous_conj.comp (a.comp (view_cont ..)))

lemma Local.tile_other (z : Local r d f) (w : e ≠ d) (s k : ℕ) :
    Local r d (tile s e k f) := by
  intro U V a
  have b (j : ℕ) (p : Bool) : f (view s j p e U) = f (view s j p e V) := by
    apply z
    intro x i h q
    have m : atRow s j p e x i d = x d := by simp [atRow,Ne.symm w]
    have u := a (atRow s j p e x i) i (m.le.trans h) (by simpa only [m] using q)
    simp only [view,u]
  simp only [tile,b]

lemma views (w : d ≠ e) (j k r s : ℕ) (b c : Bool) (U : Input) :
    view s k c e (view r j b d U) = view r j b d (view s k c e U) := by
  funext a
  have p : atRow r j b d (atRow s k c e a.1 a.2) a.2 =
      atRow s k c e (atRow r j b d a.1 a.2) a.2 := by
    funext i
    by_cases t : i = d
    · subst i; simp [atRow,w]
    simp only [atRow,if_neg t]
  simp only [view,p]
  split_ifs <;> rfl

theorem tile_commute (w : d ≠ e) (j k r s : ℕ) (f : Input → ℂ) :
    tile r d j (tile s e k f) = tile s e k (tile r d j f) := by
  funext U
  simp only [tile,map_prod,← prod_mul_distrib]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun l _ => prod_congr rfl fun t _ => ?_
  simp only [map_mul,starRingEnd_self_apply,views w]
  ring

#print axioms tile_cont
#print axioms Local.tile_other
#print axioms views
#print axioms tile_commute

end YMCS.Marked.Corner
