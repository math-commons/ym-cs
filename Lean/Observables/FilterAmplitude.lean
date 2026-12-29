import FilterPeriods

/-!
# The same unnormalized amplitudes in both marked readings
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Frozen
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}


open Corner
open Corner.Clover (pairPlan reverseTick endView mirrorField signAt)
open Corner.Freeze (With Supported push face back law remoteValue)
open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim Input input)
open Multiples (cardPair)
open Choice (reflection)
variable {w : Mesh 1} {μ : ℝ} {k j t : ℕ} {c b : ℂ} {N : Shape}
variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}
variable {a' : Plan n} {Z' : Fin n → Axis → ℤ}
variable {f₀ g₀ : Input → ℂ}

open Half XJ XJ.Match XJ.Match.Cross.Gram.Board
variable {x₀ y₀ : StateWord}

variable {Z₂ : α → Fin n → Axis → ℤ} {S₀ : α → ℕ} {H : ℝ} {τ : ℝ≥0}
variable {X₀ X₁ : α → Input → ℂ} {U : α → ℕ}
open Periodic (firstVolume frozenValue)

open Corner.Clover (listBatch Batch)
variable {i₀ : Fin m} {B : Batch (Fin m)} {X : B.Sites}


open Corner.Circuit (Setting InRange boxes coupling lengthens)
variable {L J T M U₀ U₁ : α → ℕ} {d : ℕ} {σ : ℝ} {o e : Axis}

open Periodic (regulator)
open Corner.Circuit (resize physicalAt)
variable {X₂ Y₂ T₂ : α → ℕ}

open Space (travel flat axis)
open Corner.Clover (negateAxis pair_separate)
open Corner.Circuit (Short Source turned Inputs)
open Cyclic
open Corner.Clover (mirrorPlan)
variable {H₀ : ℝ}
open Circuit (stepAt)
variable {P₂ : α → ℕ}
variable {p₀ n₀ : ℕ}

open Quantize (Pairs Table)
open CrossTrace (Grid)
open Corner.FrozenRank (crossed)
variable {L₀ : Fin m → Input → ℂ} {L₁ : α → Fin m → Input → ℂ}

open Corner.Clover (Family Spot Amplitudes Allocation ComparableMeshes)
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos series curve volumeAt multiplicity)
open Corner.FrozenRank (Mask signal priceAt FitsAll)
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ} {z₀ x₁ : ℝ}
variable {Δ : Type} [Fintype Δ] {P₀ : Mask Δ}

def column (c : Fin n → ℝ → ℝ) (x : ℝ) := fun i => c i x

lemma amplitude_signal (e : Amplitudes V G L h A₀ C₀)
    (v : Spot V G L h (z₀*p₀) q) (w : Fin n → ℂ) :
    (curve A₀ (z₀*p₀):ℂ) * ∑ i, (q i:ℂ) * w i =
      signal (bases A₀) z₀ (fun x => ∑ i, (C₀ i x:ℂ) * w i) p₀ := by
  simp only [FrozenRank.signal,mul_sum,← mul_assoc,← Complex.ofReal_mul,e.price _ _ v,Five.Exterior.Counts.Crossover.series,
    Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x a => sum_congr rfl fun i _ => ?_
  rw [Real.rpow_mul (bases_pos _ _ a).le,Real.rpow_natCast,mul_comm (C₀ i x)]

lemma front_signal (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (e : Amplitudes V G L h A₀ C₀) (v : Supplied (↑V) G l U L₁ R)
    (p : 0 < p₀) (i j : Fin m) :
    Tendsto (fun u => (priceAt (coupling G u) l (J u) (p₀*J u):ℂ) *
      frontAt (coupling G u) l (J u) (U u) (L₁ u) p₀ i j) (↑V)
      (𝓝 (signal (bases A₀) z₀ (fun x => marginal (column C₀ x) (reflectAt h.S R) i j) p₀)) := by
  obtain ⟨q,a,b,t⟩ := s.read f h p
  have w := (Complex.continuous_ofReal.continuousAt.tendsto.comp t).mul
    (v.front h s.setting s.side p b i j)
  rw [marginal,amplitude_signal e a] at w
  exact w

lemma joint_signal (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (e : Amplitudes V G L h A₀ C₀) (v : Supplied (↑V) G l U L₁ R)
    (p : 2*(Circuit.spanSize d+1) < p₀+n₀) (a : 0 < n₀) (b : n₀ < p₀) (i j : Pairs m) :
    Tendsto (fun u => (priceAt (coupling G u) l (J u) ((p₀+n₀)*J u):ℂ) *
      moreAt (coupling G u) l (J u) (U u) (L₁ u) p₀ n₀ i j) (↑V)
      (𝓝 (signal (bases A₀) z₀ (fun x => joint (column C₀ x) (reflectAt h.S R) i j)
        (p₀+n₀))) := by
  obtain ⟨q,x,y,t⟩ := s.read f h (by omega : 0 < p₀+n₀)
  have w := (Complex.continuous_ofReal.continuousAt.tendsto.comp t).mul
    (v.more h s.setting s.side s.wide p a b x.prob y i j)
  rw [joint,amplitude_signal e x] at w
  exact w

#print axioms amplitude_signal
#print axioms front_signal
#print axioms joint_signal

end YMCS.Marked.InfiniteBox.Frozen
