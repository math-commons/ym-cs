import CloverShellSubLoss
/-! A finite support specified point by point is equivalent to invariance under a simultaneous exterior refresh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

lemma detached_finite (b : ∀ x ∈ P, Detached {x} f) : Detached (P : Set (Site N)) f := by
  induction P using Finset.induction_on with
  | empty =>
    intro U V
    have q : refresh (↑(∅ : Finset (Site N))) U V = U := by funext e; simp [refresh]
    rw [q]
  | @insert v P hv ih =>
    have t := detached_union (b v (mem_insert_self _ _))
      (ih (fun x a => b x (mem_insert_of_mem a)))
    simpa only [coe_insert,Set.singleton_union] using t

lemma confined_iff : confined P f ↔ Detached (P : Set (Site N))ᶜ f := by
  constructor
  · intro h
    have y : (P : Set (Site N))ᶜ = ↑(univ \ P) := by ext x; simp
    rw [y]
    exact detached_finite (fun x a => h x (mem_sdiff.mp a).2)
  intro h x a
  exact nested (Set.singleton_subset_iff.mpr a) h

def wings (W : Finset (Site N)) := W.biUnion halo

lemma wings_size (W : Finset (Site N)) : (wings W).card ≤ W.card * 16 := by
  refine card_biUnion_le.trans ((sum_le_sum fun j _ => halo_size j).trans ?_)
  rw [sum_const,smul_eq_mul]

lemma wings_clear (e : v ∉ wings W) : Isolated (W : Set (Site N)) {v} := by
  intro x i j
  by_cases q : clear {v} x i j
  · exact Or.inr q
  have t (u : Site N) (a : u ∈ W) : clear {u} x i j :=
    (no_shared (x:=u) (v:=v) (fun b => e (mem_biUnion.mpr ⟨u,a,b⟩)) x i j).resolve_right q
  exact Or.inl ⟨fun b => (t x b).1 rfl,fun b => (t _ b).2.1 rfl,fun b => (t _ b).2.2 rfl⟩

end YMCS.Marked.Shell
end
