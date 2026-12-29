import ScreenAll
/-!
# Projective link cost with simultaneous uniform control of the integrand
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

lemma probes_conj (h : Probes P x) : Probes (fun U => conj (P U)) x := by
  refine ⟨h.1.star,h.2.1,?_⟩
  intro F
  let G : Sources N := ⟨fun e u => conj (F.fn e u),fun e => (F.cont e).star,
    fun e u => by simpa using F.bound e u⟩
  have t (U : Field N) : conj (P U * G.eval U) = conj (P U) * F.eval U := by
    simp [G,Sources.eval,map_prod]
  simp_rw [← t,integral_conj,RCLike.norm_conj]
  exact h.2.2 G

structure Size (P : Field N → ℂ) (x : ℝ) : Prop where
  cost : Cost P x
  bound : ∀ U, ‖P U‖ ≤ x

lemma Size.nn (h : Size P x) : 0 ≤ x := (norm_nonneg _).trans (h.bound 1)

lemma Size.le (h : Size P x) (e : x ≤ y) : Size P y :=
  ⟨h.cost.mono e,fun U => (h.bound U).trans e⟩

lemma Size.star (h : Size P x) : Size (fun U => conj (P U)) x := by
  refine ⟨?_,fun U => by simpa using h.bound U⟩
  intro W b q
  have t := probes_conj (h.cost _ _ (probes_conj q))
  simpa only [map_mul,starRingEnd_self_apply] using t

lemma Size.scalar (N : Shape) (z : ℂ) : Size (N:=N) (fun _ => z) ‖z‖ :=
  ⟨Cost.scalar _ _,fun _ => le_refl _⟩

lemma Size.zero (N : Shape) : Size (N:=N) (fun _ => 0) 0 := by simpa using scalar N 0
lemma Size.one (N : Shape) : Size (N:=N) (fun _ => 1) 1 := by simpa using scalar N 1

lemma Size.add (h : Size P x) (g : Size Q y) : Size (fun U => P U + Q U) (x+y) :=
  ⟨h.cost.add g.cost,fun U => (norm_add_le _ _).trans (add_le_add (h.bound U) (g.bound U))⟩

lemma Size.sub (h : Size P x) (g : Size Q y) : Size (fun U => P U - Q U) (x+y) :=
  ⟨h.cost.sub g.cost,fun U => (norm_sub_le _ _).trans (add_le_add (h.bound U) (g.bound U))⟩

lemma Size.mul (h : Size P x) (g : Size Q y) : Size (fun U => P U * Q U) (x*y) :=
  ⟨h.cost.mul g.cost,fun U => by rw [norm_mul]; exact mul_le_mul (h.bound U) (g.bound U) (norm_nonneg _) h.nn⟩

#print axioms probes_conj
#print axioms Size.star
#print axioms Size.mul

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
