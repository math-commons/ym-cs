import SpectralAlgebra
import IntervalGrowth

/-!
# Continuation of products centered at each measured box's own expectation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1} {u v : ℝ}

variable {G : Ultrafilter α}
variable {F I : Finset (Fin n) → ℝ → ℂ}


lemma Fractional.sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i, Fractional (f i)) : Fractional (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using Fractional.const 0
  | @insert i s e ih => simpa only [sum_insert e] using (h i).add ih

lemma Fractional.prod {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i, Fractional (f i)) : Fractional (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using Fractional.const 1
  | @insert i s e ih => simpa only [prod_insert e] using (h i).mul ih

def recenter (F : Finset (Fin n) → ℝ → ℂ) (s : ℝ) :=
  ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ i ∈ univ \ T, -F {i} s) * F T s

lemma fractional_recenter (p : ∀ S, Fractional (F S)) : Fractional (recenter F) := by
  have l (i : Fin n) : Fractional (fun s => -F {i} s) := by
    simpa only [neg_one_mul] using (Fractional.const (-1)).mul (p {i})
  exact Fractional.sum _ _ fun T => (Fractional.prod (univ \ T) _ l).mul (p T)

def Curves (k : ℤ) (X : Samples n) (ρ : ℝ) (P : Fin n → Label)
    (T U V M : Arm w H) (F : Finset (Fin n) → ℝ → ℂ) :=
  ∀ S, OrdinaryLimit k T U V M (commonTest k X ρ P S w) (F S)

lemma Curves.fractional [H.NeBot] (a : Curves k X ρ P T U V M F) :
    Fractional (recenter F) := by
  have e : OrdinaryLimit k T U V M (commonTest k X ρ P ∅ w) (fun _ => 1) := by
    refine ⟨(a ∅).toControl,fun S => tendsto_const_nhds.congr fun i => ?_⟩
    unfold plain pullTest commonTest stringTest clusterPort cluster
    simp only [filter_empty,prod_empty,prod_const_one]
    exact (normalized (beta_pos _).le k (1:ℂ)).symm
  have y := e.weighted.spectral
  simp only [mul_one] at y
  exact fractional_recenter fun S => ⟨_,fun s _ =>
    Complex.ofReal_ne_zero.mpr (ratio_pos _ _ _ _ _).ne',y,(a S).weighted.spectral⟩

lemma curves_cluster {T U V M : Arm w (G:Filter α)}
    (h : ∀ S, Control k T U V M (commonTest k X ρ P S w)) :
    ∃ F, Curves k X ρ P T U V M F := by
  choose f a using fun S => (h S).cluster
  exact ⟨f,a⟩

lemma borrowed_single (k : ℤ) (ρ : ℝ) (P : Fin n → Label) (x : Marks w n) (u : α)
    (i : Fin n) : -borrowed k ρ P {i} x u = renormShift k ρ P i (w u) := by
  simp only [borrowed,basedWord,moment,prod_singleton]
  exact mean_correction _ _ _ _ _ (x.loc u i)

lemma physical_recenter (k : ℤ) (ρ : ℝ) (P : Fin n → Label) (x : Marks w n)
    (s : ℝ) (v : ∀ S, Tendsto (borrowed k ρ P S x) H (𝓝 (F S s))) :
    Tendsto (localRead k P ∘ x.obs) H (𝓝 (recenter F s)) := by
  have b := tendsto_finsetSum (univ : Finset (Fin n)).powerset fun T _ =>
    (tendsto_finsetProd (univ \ T) fun i _ => (v {i}).neg).mul (v T)
  refine b.congr fun i => ?_
  simp only [Function.comp_apply,borrowed_single]
  exact (exact_recenter k ρ P x i).symm

#print axioms Fractional.sum
#print axioms Fractional.prod
#print axioms fractional_recenter
#print axioms Curves.fractional
#print axioms curves_cluster
#print axioms borrowed_single
#print axioms physical_recenter

end YMCS.Marked.XJ.Match.GapContinuation
