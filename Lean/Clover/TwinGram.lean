import TwinHaar
/-!
# Tensor product of a determinant and a conjugate determinant on reflected halves
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

def detPair (k : ℤ) (A : Both N) := determinant k A.1 * conj (determinant k A.2)

lemma det_cont (k : ℤ) : Continuous (detPair (N:=N) k) :=
  ((determinant_continuous k).comp continuous_fst).mul
    (Complex.continuous_conj.comp ((determinant_continuous k).comp continuous_snd))

variable (c : Cut N)

theorem positive_expansion (B : Both N) (k : ℤ) :
    Expansion (fun V U : Both N => detPair k (splice c B U V)) :=
  ((c.expansion B.1 k).pull continuous_fst).mul
    (((c.expansion B.2 k).pull continuous_snd).conjugate)

def gram (B : Both N) (k : ℤ) (f g : Both N → ℂ) :=
  ∫ U, ∫ V, detPair k (splice c B U V) * (f U * conj (g V)) ∂law N ∂law N

theorem arithmetic (B : Both N) (k : ℤ) {f g : Both N → ℂ}
    (h : Continuous f) (v : Continuous g) :
    2 * ‖gram c B k f g‖ ≤ (gram c B k f f).re + (gram c B k g g).re ∧
      0 ≤ (gram c B k f f).re ∧ 0 ≤ (gram c B k g g).re := by
  obtain ⟨J,u,p,q,t⟩ := positive_expansion c B k
  let a := fun (l : Both N → ℂ) i => vectorEntry (law N) (p i) l
  have e {l m : Both N → ℂ} (x : Continuous l) (y : Continuous m) :
      gram c B k l m = dot (a l) (a m) := by
    unfold gram
    simp only at t
    simp_rw [t]
    exact average_entries _ _ q x y
  rw [e h v,e h h,e v v]
  exact ⟨dot_bound _ _,dot_positive _,dot_positive _⟩

#print axioms arithmetic

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
