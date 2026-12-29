import MirrorColumns
/-!
# A dimension-free cost for one projected Wilson hop, including both seams
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

def edge (i : Axis) (x y : Site N) : ℝ := if Torus.step x i = y then 1 else 0
def neighbors (i : Axis) (a b : State N) := edge i a.1 b.1 + edge i b.1 a.1
def tariff (a b : State N) := (if a = b then (2:ℝ) else 0) + ∑ i, neighbors i a b

lemma spin (i : Axis) (s t : Spin) : ‖gamma i s t‖ ≤ 1 := by
  fin_cases i <;> fin_cases s <;> fin_cases t <;> simp [gamma]

lemma proj (i : Axis) (s t : Spin) :
    ‖(1-gamma i) s t / 2‖ ≤ 1 ∧ ‖(1+gamma i) s t / 2‖ ≤ 1 := by
  have u : ‖(1 : Matrix Spin Spin ℂ) s t‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> simp
  rw [Matrix.sub_apply,Matrix.add_apply,norm_div,norm_div,Complex.norm_ofNat]
  constructor
  · linarith only [u,spin i s t,norm_sub_le ((1 : Matrix Spin Spin ℂ) s t) (gamma i s t)]
  linarith only [u,spin i s t,norm_add_le ((1 : Matrix Spin Spin ℂ) s t) (gamma i s t)]

lemma edge_size (i : Axis) (x y : Site N) (c d : Color) :
    Size (fun U => Torus.shift U i x y c d) (edge i x y) := by
  unfold Torus.shift edge
  by_cases h : Torus.step x i = y
  · simp only [if_pos h]
    have s : ‖seam x i‖ ≤ 1 := by unfold seam; split <;> simp
    exact (Size.mk ((Cost.link (x,i)).direct c d)
      (fun U => entry_le (U (x,i)).property c d)).const_mul s
  simp only [if_neg h]
  exact Size.zero N

lemma hop_size (i : Axis) (a b : State N) :
    Size (fun U => Torus.hop U i a b) (neighbors i a b) := by
  have s := proj i a.2.2 b.2.2
  exact ((edge_size i a.1 b.1 a.2.1 b.2.1).const_mul s.1).add
    ((edge_size i b.1 a.1 b.2.1 a.2.1).star.const_mul s.2)

lemma entry_size (a b : State N) :
    Size (fun U => dirac U a b) (tariff a b) := by
  have t : Size (N:=N) (fun _ => if a = b then 2 else 0) (if a = b then 2 else 0) := by
    simpa [apply_ite norm] using Size.scalar N (if a = b then 2 else 0)
  exact t.sub (Size.sum (fun i => hop_size i a b) univ)

#print axioms proj
#print axioms edge_size
#print axioms hop_size
#print axioms entry_size

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
