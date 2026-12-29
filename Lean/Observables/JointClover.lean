import JointOutput

/-!
# Physically normalized, centered observations at fixed resolution
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}


def fieldAt (M : Shape) (A : Locations n) (P : Fin n → Label) (i : Fin n) :=
  baseY (N:=M) (fun j => snap (M j) (A i j)) (P i)

def word (A : Locations n) (P : Fin n → Label) (F : ℝ) (I : Laws M) :=
  (((4:ℂ) * ((F:ℂ)/4)^4)^n) * I.normalizedProbe fun U =>
    ∏ i, (fieldAt M A P i U - I.normalizedProbe (fieldAt M A P i))

def outputWord (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) :=
  word A P u.1 (outputLaw l τ k u.2 u.1 M)

lemma raw_word (k : ℤ) (o : Mesh 1) (A : Locations n) (P : Fin n → Label) :
    word A P (beta 1 o.a) (Laws.start o.sides (beta 1 o.a) k) = localRead k P (rounded o A) := by
  have r (U : Field o.sides) (i : Fin n) :
      fieldAt o.sides A P i U - expectation (beta 1 o.a) k (fieldAt o.sides A P i) =
        ((o.a:ℂ)^4 / 4) * localQ o.a (beta 1 o.a) k (P i) ((rounded o A).node i) U :=
    bare_factor o k (P i) ((rounded o A).node i) U
  simp only [word,initial_probe,r,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,expect_factor]
  rw [← mul_assoc,← mul_pow]
  have x : (o.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.pos.ne'
  have y : (4:ℂ) * ((↑(beta 1 o.a):ℂ)/4)^4 * ((o.a:ℂ)^4 / 4) = 1 := by
    rw [beta,mul_one,Complex.ofReal_div,Complex.ofReal_ofNat]
    field_simp
  rw [y,one_pow,one_mul]
  rfl

lemma centered_output (g : ObservedTheory l τ k V) (w : Inside V M F)
    (A : Locations n) (P : Fin n → Label) :
    ∃ z, Tendsto (outputWord l τ k M A P) (band F) (𝓝 z) := by
  let W := fieldAt M A P
  let J := fun u : ℝ × ℕ => outputLaw l τ k u.2 u.1 M
  let c := fun i => ∫ U, W i U * limitValue l τ k M F U ∂prior M
  have t (i : Fin n) : Continuous (W i) := Y_continuous 1 _ _
  have y (i : Fin n) : Tendsto (fun u => (J u).normalizedProbe (W i)) (band F) (𝓝 (c i)) :=
    fixed_probe g w (W i) (t i)
  let D := fun (u : ℝ × ℕ) (U : Field M) => ∏ i, (W i U - (J u).normalizedProbe (W i))
  let E := fun U : Field M => ∏ i, (W i U - c i)
  have l₁ (u) : Continuous (D u) :=
    continuous_finsetProd _ fun i _ => (t i).sub continuous_const
  have l₂ (U) : Tendsto (fun u => D u U) (band F) (𝓝 (E U)) :=
    tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (y i)
  have e (i : Fin n) : ∃ B : ℝ, ∀ᶠ u in band F,
      ∀ U, ‖W i U - (J u).normalizedProbe (W i)‖ ≤ B := by
    obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn (t i).continuousOn
    refine ⟨B+(‖c i‖+1),?_⟩
    filter_upwards [(y i).norm.eventually (gt_mem_nhds (lt_add_one _))] with u r U
    exact (norm_sub_le ..).trans (add_le_add (b U (Set.mem_univ _)) r.le)
  choose B b using e
  have m : ∀ᶠ u in band F, ∀ U, ‖D u U‖ ≤ ∏ i, B i := by
    filter_upwards [eventually_all.mpr b] with u r U
    unfold D
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => r i U
  have q := output_probe g w l₁ l₂ m
  have v := (show Tendsto Prod.fst (band F) (𝓝 F) from tendsto_fst).ofReal
  have d := (((v.div_const 4).pow 4).const_mul (4:ℂ)).pow n
  exact ⟨_,d.mul q⟩

#print axioms raw_word
#print axioms centered_output

end YMCS.Marked.XJ.Match.Compatible
