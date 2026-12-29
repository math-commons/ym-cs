import SignedFivePatchWitness
/-! Transfer bound for a positive density of marked neighborhoods. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {η K : ℝ}

def PatchEchoes (k : ℤ) (l c : ℝ) (w b j : ℕ) (q : Mesh 1) :=
  ∀ r i : ℕ, 2 ≤ span r i → FitTime q (span r i) →
    ∀ (f : Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
      PatchDense (echoShape q r i) r w b f t →
        readout (beta 1 q.a) k (echoShape q r i) (expand r 2 i f) ≤ (q.a^j)^(span r i)

theorem patch_echoes (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (v : 0 < w) (e₀ : 0 < b) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, PatchEchoes k l c w b j q := by
  have z : 0 < L 2/(32*w) := div_pos (h 2) (by positivity)
  letI : NeZero b := ⟨e₀.ne'⟩
  have h₀ : 0 < L 2/(32*w)/(Fintype.card (Slots b):ℝ) := by positivity
  filter_upwards [middle h,steady_time h (fun _ b => abundant k b p y h₀ (h 2) j)]
    with q s b r i a e f t g o
  obtain ⟨n,u,x,v₀⟩ := o
  have d : span r i ≤ (echoShape q r i 2).val := le_max_right _ _
  obtain ⟨S,m,y₀⟩ := v₀.copies d
  rw [Fintype.card_fin] at m
  have u₀ : L 2/(32*w) * beta 1 q.a ≤ S.card := by
    rw [m]
    exact many_copies v (s 2).1 e x
  let Q := adjusted q (span r i) a
  refine (reading_cost Q k (expand r 2 i f)).trans ?_
  exact b _ a e _ _ g (fun U l => patch_rate U (y₀ _ l) e₀ u₀) _ (time_small q h (s 2).2 e)

lemma pay_patch (p : Fund k q) (z : PatchEchoes k l c w m (j+1) q) (b : block r 2 f)
    (h : 4*(r+1) ≤ lengthT q) (y : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (v : PatchDense (echoShape q r (times q r)) r w m f t) :
    Stitched k q j r f (r+1) 0 := by
  obtain ⟨i,a,d⟩ := fits_repeat q h
  exact .paid b (prepay p b i d (z _ _ a d _ _ y v))

end YMCS.Marked.Shell.LocalPhase
end
