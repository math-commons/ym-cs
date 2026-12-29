import SlabPadSampling

/-!
# Fixed-torus convergence supplies the starting bound for every subset
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}
open Five.Exterior
open ThermalBound (Scalar)
variable {V : Fin n → Vertex}

theorem products (l : ℕ) : SeparatedProducts (l:ℤ) := by
  simpa using Torus.Continuum.centered_products (l:ℤ)

lemma sample_limit (l : ℕ) (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c)
    (i e : Axis) (T : Finset Vertex) :
    ∃ z : ℂ, Tendsto (sample l a b c i e T) BoxControl.fine (𝓝 z) := by
  let f := (Fintype.equivFin T).symm
  let V := fun j => (f j).val
  have g : Function.Injective V := Subtype.val_injective.comp f.injective
  have p : univ.image V = T := by
    ext v
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => h ▸ (f j).property,fun q =>
      ⟨f.symm ⟨v,q⟩,by simp [V]⟩⟩
  obtain ⟨z,y⟩ := (high_iff _).mpr (products l) _ (fun _ => diag i) _
    (good_pattern A B D e g)
  refine ⟨z,((y.comp (arrive A B D e V)).congr fun w => ?_)⟩
  exact (read_sample l (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) i e g w).symm.trans
    (congrArg (fun R => sample l a b c i e R w) p)

theorem seed (l : ℕ) : Seed l := by
  intro n m
  have y : 2 ≤ n := by omega
  choose z g using sample_limit l y y y
  let S := (univ : Finset (Axis × Axis × Finset Vertex))
  let F (p : Axis × Axis × Finset Vertex) := ‖z p.1 p.2.1 p.2.2‖
  let C := 1 + ∑ p ∈ S, F p
  have b (p) : 0 ≤ F p := norm_nonneg _
  have u : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun p _ => b p)
  refine ⟨C,by linarith,?_⟩
  have h (i e : Axis) (T : Finset Vertex) :
      ∀ᶠ w in BoxControl.fine, ‖sample l n n n i e T w‖ ≤ C^T.card := by
    rcases T.eq_empty_or_nonempty with rfl|v
    · exact Eventually.of_forall fun w => by
        have d : 0 ≤ beta 1 w.a := by have := w.pos;unfold beta;positivity
        unfold sample value word
        simp [normalized d]
    have t : ‖z i e T‖ < C :=
      lt_add_of_pos_of_le zero_lt_one (single_le_sum (f:=F) (fun p _ => b p)
        (show (i,e,T) ∈ S from mem_univ _))
    exact ((g i e T).norm.eventually (gt_mem_nhds t)).mono fun _ a =>
      (le_of_lt a).trans (le_self_pow₀ u (card_pos.mpr v).ne')
  exact eventually_all.mpr fun i => eventually_all.mpr fun e => eventually_all.mpr (h i e)

theorem polynomial (s : Scalar l r) : Polynomial l := by
  obtain ⟨K,q,h⟩ := affordable s
  exact iterate (seed l) q h

#print axioms products
#print axioms sample_limit
#print axioms seed
#print axioms polynomial

end YMCS.Marked.Padding
