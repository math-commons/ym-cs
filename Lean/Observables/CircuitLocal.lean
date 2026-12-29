import CircuitPrice

/-!
# Local diagonal limits provide the strip bounds for macroscopic separations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
open Torus Torus.ShortTrace Torus.ObservationGrid
open Torus.Bridge Chart
open Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts
open Five.Exterior.Counts.Crossover (Scale count)
open InfiniteBox.Discrete (number)
open Clover (Domain bulkWeight)
open Freeze (With Supported)
open Stress (bareList bare_valid unitWeight)
variable {l d p k n m : ℕ} {σ B : ℝ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι} {G : ι → Mesh 1}
variable {L U T X Y J K R S D M : ι → ℕ}
variable {F₀ G₀ : ι → Chart.Input → ℂ}

def Short (φ : Filter ι) (G : ι → Mesh 1) (R : ι → ℕ) :=
  ∃ H : ℝ, ∀ᶠ i in φ, (G i).a * (R i:ℝ) ≤ H

def physicalAt (G : ι → Mesh 1) (l : ℕ) (F : ι → Chart.Input → ℂ)
    (X Y T : ι → ℕ) (i : ι) := atBox (coupling G i) l (F i) (X i) (Y i) (T i)

structure Source (V : Ultrafilter ι) (G : ι → Mesh 1) (L : ι → ℕ) (l : ℕ)
    (R : ι → ℕ) (F : ι → Chart.Input → ℂ) : Prop where
  legal : ∀ᶠ i in (V:Filter ι), With 2 (R i) (F i)
  diagonal : ∀ X Y T, InRange (↑V) L X → InRange (↑V) L Y → InRange (↑V) L T →
    ∃ z, Tendsto (physicalAt G l (fun i => Freeze.face 2 (R i) 0 (F i) (F i)) X Y T)
      (↑V) (𝓝 z)

structure Inputs (V : Ultrafilter ι) (G : ι → Mesh 1) (L : ι → ℕ) (l : ℕ)
    (R : ι → ℕ) (F H : ι → Chart.Input → ℂ) : Prop where
  small : Short (↑V) G R
  localRight : ∀ᶠ i in (V:Filter ι), With 2 (R i) (H i)
  left : Source V G L l R F
  right : Source V G L l R (turned R H)

lemma Source.allowed (f : Source V G L l R F₀) (a : Setting V G L l d σ)
    (x : InRange (↑V) L X) (y : InRange (↑V) L Y)
    (u : InRange (↑V) L (fun i => Freeze.ticks (R i) (K i) 0)) :
    Allowed (↑V) l (coupling G) X Y R K F₀ := by
  obtain ⟨z,e⟩ := f.diagonal _ _ _ x y u
  obtain ⟨b,_,t⟩ := a.heat x y u
  have j := (Complex.continuous_re.tendsto _).comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp t).mul e)
  exact ⟨f.legal,_,j.eventually_le_const (lt_add_one _)⟩

lemma Inputs.separated (f : Inputs V G L l R F₀ G₀) (a : Setting V G L l d σ)
    (x : InRange (↑V) L X) (y : InRange (↑V) L Y) (t : InRange (↑V) L T)
    (v : lengthens (↑V) G D) (b : ∀ᶠ i in (V:Filter ι), 2*D i + 2*L i ≤ T i) :
    Separated V l d (coupling G) X Y R T D F₀ G₀ := by
  have e := v.above f.small
  have u : InRange (↑V) L (fun i => Freeze.ticks (R i) (room T D i) 0) := by
    apply t.shorten
    filter_upwards [b,e,a.wide.live] with i g w j
    unfold Freeze.ticks room
    omega
  exact ⟨((b.and e).and a.wide.live).mono (fun _ g => by omega),
    a.tail (x.long a.wide) (y.long a.wide) (v.drop f.small a.fine),
    f.localRight,f.left.allowed a x y u,f.right.allowed a x y u⟩

#print axioms Source.allowed
#print axioms Inputs.separated

end YMCS.Marked.Corner.Circuit
