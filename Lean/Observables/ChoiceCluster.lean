import ChoicePositive

/-!
# A bound on every finite combination in any cluster state
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

def mean (l : ℕ) (x : StateWord) := plane l x.data

lemma Converges.unit [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) : χ empty = 1 :=
  tendsto_nhds_unique ((g empty).congr' (h.unit l)) tendsto_const_nhds

lemma Converges.wait [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (x : StateWord) (t : ℝ≥0) :
    χ (advance x t) = χ x :=
  tendsto_nhds_unique (g _) ((g x).congr' (h.translate l x.upper.1 (clock t)))

lemma anchor_test (h : Grows J B₀ N₀) (s : Scalar l r) (c : Fin m → ℂ) (R : Fin m → StateWord) :
    Tendsto (fun i => testAt c R (readPair l ((B₀ i).period (N₀ i)))) J
      (𝓝 (testAt c R (InfiniteBox.kernel l))) :=
  (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      ((h.anchor s (pair_inj (R j).upper (R k).upper)).const_mul (InfiniteBox.sign (R k).data)).const_mul
        (c j * conj (c k)))

lemma allowance_limit (h : Grows J B₀ N₀) (v : 0 < μ) (d : ℕ) :
    Tendsto (fun i => allowance d μ (N₀ i)) J (𝓝 ((d:ℝ)-1)) := by
  have t := (exp_fades v (pref d)).comp (grow_two.comp h.1)
  simpa only [allowance,Function.comp_apply,mul_zero,add_zero] using
    (((t.const_mul (7:ℝ)).const_add (d:ℝ)).sub_const 1)

theorem Converges.bound [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (c : Fin m → ℂ) (R : Fin m → StateWord) :
    ‖sumAt c R χ - sumAt c R (mean l)‖^2 ≤ |testAt c R (InfiniteBox.kernel l)| * (r-1:ℝ) := by
  obtain ⟨P,z,d,μ,f,b,u,v,a⟩ := s
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  have k : Tendsto (fun i => sumAt c R (sample l (B₀ i) (anchorTime N₀ i))) J
      (𝓝 (sumAt c R (mean l))) := sum_limit c fun j => h.1.anchor s (R j).upper.1
  have w : Tendsto (fun i => sumAt c R (observations l B₀ τ i)) J (𝓝 (sumAt c R χ)) :=
    sum_limit c fun j => g (R j)
  refine (le_of_tendsto_of_tendsto ((w.sub k).norm.pow 2)
    ((anchor_test h.1 s c R).abs.mul (allowance_limit h.1 v d)) (h.compare f a b v R c)).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr u) le_rfl) (abs_nonneg _)

#print axioms Converges.unit
#print axioms Converges.wait
#print axioms anchor_test
#print axioms allowance_limit
#print axioms Converges.bound

end YMCS.Marked.InfiniteBox.Choice
