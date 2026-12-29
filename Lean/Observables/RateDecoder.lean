import RateUnique

/-!
# Continuous recovery even where spectral values coalesce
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

theorem decoder (m : ℕ) :
    ∃ f : (Fin m → ℝ) → Fin m → ℝ, Continuous f ∧ ∀ a, Sorted a → f (moments a) = a := by
  let X := {a : Fin m → ℝ | Sorted a}
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (Sorted.compact m)
  let g : X → Fin m → ℝ := fun a => moments a.val
  have y : Continuous g := (moments_cont m).comp continuous_subtype_val
  have e : Function.Injective g := fun a b z => Subtype.ext (Sorted.unique a.prop b.prop z)
  have u := y.isClosedEmbedding e
  let t := Equiv.ofInjective g e
  have w : g ∘ t.symm = (Subtype.val : Set.range g → _) := by
    funext a
    exact congrArg Subtype.val (t.apply_symm_apply a)
  have b : Continuous t.symm := u.isEmbedding.continuous_iff.mpr (w.symm ▸ continuous_subtype_val)
  let v : ContinuousMap (Set.range g) (Fin m → ℝ) :=
    ⟨Subtype.val ∘ t.symm,continuous_subtype_val.comp b⟩
  obtain ⟨f,p⟩ := ContinuousMap.exists_restrict_eq u.isClosed_range v
  refine ⟨f,f.continuous,fun a q => ?_⟩
  have z : f (moments a) = (t.symm (t ⟨a,q⟩)).val := DFunLike.congr_fun p (t ⟨a,q⟩)
  rw [z,t.symm_apply_apply]

def decode (a : Fin m → ℝ) := (decoder m).choose a

lemma decode_cont (m : ℕ) : Continuous (decode (m:=m)) := (decoder m).choose_spec.1

lemma Sorted.decode (p : Sorted a) : decode (moments a) = a :=
  (decoder m).choose_spec.2 a p

#print axioms decoder
#print axioms decode_cont
#print axioms Sorted.decode

end YMCS.Marked.Corner.Clover.Rate
