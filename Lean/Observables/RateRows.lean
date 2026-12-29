import FilterComplete

/-!
# A sector with integral coefficients can be represented by an ordered list
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

structure Sorted (a : Fin m → ℝ) : Prop where
  down : Antitone a
  unit : ∀ i, a i ∈ Set.Icc (0:ℝ) 1

theorem arrange (s : ∀ x ∈ S₀, x ∈ Set.Icc (0:ℝ) 1)
    (v : ∀ x ∈ S₀, ∃ j : ℕ, (j:ℝ) = c x) (u : ∑ x ∈ S₀, c x = (m:ℝ)) :
    ∃ a : Fin m → ℝ, Sorted a ∧ ∀ f : ℝ → ℝ, ∑ i, f (a i) = ∑ x ∈ S₀, c x * f x := by
  let t := fun x : S₀ => (v _ x.prop).choose
  have e (x : S₀) : (t x:ℝ) = c x := (v _ x.prop).choose_spec
  let I := Σ x : S₀, Fin (t x)
  have y : Fintype.card I = m := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin]
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_sum]
    simp_rw [e]
    rw [sum_coe_sort,u]
  let E : Fin m ≃ I := (Fintype.equivFinOfCardEq y).symm
  let b : Fin m → ℝ := fun i => (E i).1.val
  let P := Tuple.sort (fun i => OrderDual.toDual (b i))
  have h : Antitone (b ∘ P) := fun _ _ p =>
    Tuple.monotone_sort (fun i => OrderDual.toDual (b i)) p
  refine ⟨b ∘ P,⟨h,fun i => s _ (E (P i)).1.prop⟩,fun f => ?_⟩
  have g := (P.trans E).sum_comp (fun i : I => f i.1.val)
  refine g.trans ?_
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,e]
  exact sum_coe_sort S₀ (fun x => c x*f x)

def powered (a : Fin m → ℝ) (z : ℝ) := fun i => (a i)^z

lemma Sorted.powered (v : Sorted a) (p : 0 < z) : Sorted (powered a z) := by
  exact ⟨fun i _ e => Real.rpow_le_rpow (v.unit _).1 (v.down e) p.le,
    fun i => ⟨Real.rpow_nonneg (v.unit i).1 _,Real.rpow_le_one (v.unit i).1 (v.unit i).2 p.le⟩⟩

#print axioms arrange
#print axioms Sorted.powered

end YMCS.Marked.Corner.Clover.Rate
