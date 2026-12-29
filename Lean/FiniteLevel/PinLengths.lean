import PinCeiling
/-!
# All powers used for cooling are the original signed integrals at longer integer times
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

def lengthIndex (m j : ℕ) : ℕ → ℕ
  | 0 => halfIndex m j
  | d+1 => twice (lengthIndex m j d)

lemma layer_count (d : ℕ) :
    ((regularGrid m).lattice (panel n (2^d)) j 2).val = twice (lengthIndex m j d) + 1 := by
  induction d with
  | zero =>
    rw [pow_zero,lengthIndex]
    exact first_count n m j
  | succ d ih =>
    change ((regularGrid m).side j (2^(d+1))).val = _
    change ((regularGrid m).side j (2^d)).val = _ at ih
    rw [Schedule.side_exact _ _ (by positivity : 0 < 2^d)] at ih
    rw [Schedule.side_exact _ _ (by positivity : 0 < 2^(d+1)),pow_succ',
      mul_assoc,ih,lengthIndex]
    unfold twice
    omega

theorem layers_eq (d : ℕ) :
    (half n m j h).layers (sides (spatial n m j)) d =
      (single n m j h).iterate (sides (spatial n m j)) (lengthIndex m j d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Kernel.layers,ih,lengthIndex,twice,Kernel.split,Kernel.square,single,
      Kernel.iterate_symm _ (reverse_thermal h _ _)]

theorem many_steps (i t : ℕ)
    (e : ((regularGrid m).lattice (panel n i) j 2).val = twice t + 1) :
    CapSignal.part (regularGrid m) l n i j =
      ((single n m j h).iterate (sides (spatial n m j)) t).mass (sides (spatial n m j)) := by
  unfold CapSignal.part
  rw [exact_trace (N:=(regularGrid m).lattice (panel n i) j) h _ _ e]
  change (((single n m j h).iterate (sides (spatial n m j)) (twice t)).loop
    (sides (spatial n m j))).re = _
  rw [twice,single,Kernel.even_mass _ (reverse_thermal h _ _),Complex.ofReal_re]

theorem layer_reading (d : ℕ) :
    CapSignal.part (regularGrid m) l n (2^d) j =
      ((half n m j h).layers (sides (spatial n m j)) d).mass (sides (spatial n m j)) := by
  rw [layers_eq]
  exact many_steps n m j h _ _ (layer_count n m j d)

def chilled (l n m j d : ℕ) (C : ℝ) :=
  CapSignal.part (regularGrid m) l n (2^d) j ^ 2 <
    C * CapSignal.part (regularGrid m) l n (2^(d+1)) j

theorem cool_wall {b C : ℝ} {d : ℕ} (p : 0 < b) (c : 0 < C)
    (t : C ≤ (b*C)^(2^(d+1))) (u : wins l n m j b) :
    ∃ i ≤ d, chilled l n m j i C := by
  obtain ⟨I,f,e,o,H,y,_⟩ := unpaired (filled (Row (spatial n m j))) l
  obtain ⟨x,v⟩ := u
  rw [short_diag n m j y,long_diag n m j y,first_reading n m j y] at v
  obtain ⟨i,z,a⟩ := Kernel.cool _ (half_symm n m j y) p c t v
  refine ⟨i,z,?_⟩
  rw [chilled,layer_reading n m j y,layer_reading n m j y]
  exact a

#print axioms layer_count
#print axioms layers_eq
#print axioms many_steps
#print axioms layer_reading
#print axioms cool_wall

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
