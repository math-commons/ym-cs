import SlabRankTest

/-!
# Selection before removing the polynomial regulator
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

variable {δ : ℝ}

def SmallTest (m : ℕ) (δ x A B D : ℝ) (L R : (Fin m → ℂ) → ℝ) :=
  ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧
    δ*(m*x^4 - (1+δ)*A^2) * L z ≤ leakage m δ x A B D * R z

lemma separates (F : Fin m → Port a b r → ℂ) (c : ∀ i, Continuous (F i)) :
    ∃ (f : Fin m → Fin 3 → Mask (Port a b r)) (g : Fin m → Fin 3 → ℂ),
      F = fun i => mixture (f i) (g i) := by
  have v (i : Fin m) : ∃ (f : Fin 3 → Mask (Port a b r)) (g : Fin 3 → ℂ),
      F i = mixture f g := by
    obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn (c i).continuousOn
    exact separate (one_pos.trans_le (le_max_right B 1)) (c i).measurable
      (fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _))
  choose f g e using v
  exact ⟨f,g,funext e⟩

set_option maxHeartbeats 1200000 in
theorem polynomial_rank (v : 0 ≤ β) (q : 0 < m) (j l a b : ℕ) (u : s = r+1+r)
    (e : t = r+1+(r+1+r)) (W : Fin m → Port a b r → ℂ) (c : ∀ i, Continuous (W i))
    (x : ℝ) (y : 0 < δ) :
    SmallTest m δ x (total (rect a b r r) β j l).re (total (rect a b r s) β j l).re
      (total (rect a b s s) β j l).re
      (fun z => (normEntry (count a b t t) β j l (blend (central e W) z)).re)
      (fun z => (normEntry (count a b r r) β j l (blend W z)).re) := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) v j h)
  obtain ⟨f,g,rfl⟩ := separates W c
  obtain ⟨z,b₀,a₀⟩ := test_rank T q u e f g x y
  refine ⟨z,b₀,?_⟩
  dsimp only
  erw [← central_read (N:=D) e f g z,← blend_read (N:=D) f g z,
    ← norm_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=v) (h:=h) T _ _,
    ← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T _ _,
    ← total_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b r s) (F:=F) (j:=j) (count a b r s) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b s s) (F:=F) (j:=j) (count a b s s) (p:=v) (h:=h) T]
  exact a₀

#print axioms separates
#print axioms polynomial_rank

end YMCS.Marked.Padding
