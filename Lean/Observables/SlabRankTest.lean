import SlabRankError

/-!
# A common finite transfer for a combination of arbitrary tests
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open scoped Matrix.Norms.Frobenius
variable {δ : ℝ}

def blend {Ω : Type} (F : Fin m → Ω → ℂ) (z : Fin m → ℂ) (U : Ω) :=
  ∑ i, z i * F i U

lemma empty_double (T : Gate (model p j h) I) (u : s = r+1+r) :
    emptyMatrix T s = emptyMatrix T r * emptyMatrix T r := by
  unfold emptyMatrix
  rw [← T.join u]
  congr 1
  simp [concat,Mask.pull,Mask.both,Mask.mul,Mask.empty]

lemma blend_matrix (T : Gate (model p j h) I) (f : Fin m → S → Mask (Interior N r))
    (g : Fin m → S → ℂ) (z : Fin m → ℂ) :
    testMatrix T (fun i : Fin m × S => f i.1 i.2) (fun i => z i.1 * g i.1 i.2) =
      combine (fun i => testMatrix T (f i) (g i)) z := by
  simp only [testMatrix,combine,Fintype.sum_prod_type,Finset.smul_sum,smul_smul]

lemma blend_read (f : Fin m → S → Mask (Interior N r))
    (g : Fin m → S → ℂ) (z : Fin m → ℂ) :
    mixture (fun i : Fin m × S => f i.1 i.2) (fun i => z i.1 * g i.1 i.2) =
      blend (fun i => mixture (f i) (g i)) z := by
  funext U
  simp only [mixture,Fintype.sum_prod_type,blend,Finset.mul_sum,mul_assoc]

def central (e : t = r+1+(r+1+r)) (F : Fin m → Interior N r → ℂ) (i : Fin m) :=
  F i ∘ Padding.segment e

lemma central_read (e : t = r+1+(r+1+r)) (f : Fin m → S → Mask (Interior N r))
    (g : Fin m → S → ℂ) (z : Fin m → ℂ) :
    mixture (fun i : Fin m × S => betweenMask e (f i.1 i.2)) (fun i => z i.1 * g i.1 i.2) =
      blend (central e (fun i => mixture (f i) (g i))) z := by
  rw [between_read,blend_read]
  rfl

lemma test_rank (T : Gate (model p j h) I) (q : 0 < m) (u : s = r+1+r)
    (e : t = r+1+(r+1+r)) (f : Fin m → S → Mask (Interior N r))
    (g : Fin m → S → ℂ) (x : ℝ) (y : 0 < δ) :
    let U := emptyMatrix T r
    let V := emptyMatrix T s
    let F := fun i : Fin m × S => f i.1 i.2
    let G := fun i => betweenMask e (F i)
    let coef := fun (z : Fin m → ℂ) (i : Fin m × S) => z i.1 * g i.1 i.2
    ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧
      (δ*(m*x^4-(1+δ)*((gram U U).re)^2)) *
      (gram (testMatrix T G (coef z)) (testMatrix T G (coef z))).re ≤
      leakage m δ x (gram U U).re (gram U V).re (gram V V).re *
      (gram (testMatrix T F (coef z)) (testMatrix T F (coef z))).re := by
  obtain ⟨z,b,k⟩ := small_direction q (fun i => testMatrix T (f i) (g i))
    _ _ (empty_double T u) x y
  refine ⟨z,b,?_⟩
  simp only [between_matrix T,blend_matrix,gram_sq]
  exact k

#print axioms empty_double
#print axioms blend_matrix
#print axioms blend_read
#print axioms central_read
#print axioms test_rank

end YMCS.Marked.Padding
