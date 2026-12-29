import WindowSection
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Window

abbrev Joint (l : ℕ+) (M : Shape) := Field (fine l M) × Field M

def action (g : Frames M) (p : Joint l M) : Joint l M :=
  (rotate (expand l M g) p.1,rotate g p.2)

lemma neutral (p : Joint l M) : action 1 p = p := by
  ext <;> simp [action,expand,rotate]

lemma compose (g f : Frames M) (p : Joint l M) :
    action g (action f p) = action (g*f) p := by
  apply Prod.ext <;> funext i <;>
    simp [action,expand,rotate,mul_assoc]

lemma action_cont (l : ℕ+) (M : Shape) :
    Continuous (Function.uncurry (action (l := l) (M := M))) := by
  unfold Function.uncurry action rotate expand
  exact Continuous.prodMk (continuous_pi fun e => by fun_prop)
    (continuous_pi fun e => by fun_prop)

variable {S : Set (Joint l M)}

def saturation (S : Set (Joint l M)) :=
  Function.uncurry action '' ((Set.univ : Set (Frames M)) ×ˢ S)

lemma orbit_iff (p : Joint l M) :
    p ∈ saturation S ↔ ∃ g : Frames M, ∃ z ∈ S, action g z = p := by
  constructor
  · rintro ⟨⟨g,z⟩,⟨_,a⟩,e⟩
    exact ⟨g,z,a,e⟩
  · rintro ⟨g,z,a,e⟩
    exact ⟨(g,z),⟨Set.mem_univ _,a⟩,e⟩

theorem stable (g : Frames M) (p : Joint l M) :
    action g p ∈ saturation S ↔ p ∈ saturation S := by
  rw [orbit_iff,orbit_iff]
  constructor
  · rintro ⟨f,z,h,e⟩
    refine ⟨g⁻¹*f,z,h,?_⟩
    rw [← compose,e,compose,inv_mul_cancel,neutral]
  · rintro ⟨f,z,h,rfl⟩
    exact ⟨g*f,z,h,(compose _ _ _).symm⟩

/-- No section is selected and no multiplicity from stabilizers enters.
The orbit of a compact chart is Borel on the full joint space. -/
def orbit (h : IsCompact S) : Window l M where
  region := saturation S
  borel := ((isCompact_univ.prod h).image (action_cont l M)).measurableSet
  frames g U V _ := stable g (U,V)

theorem chart (h : IsCompact S) {U : Field (fine l M)} {V : Field M}
    (hV : ∀ g z, z ∈ S → rotate g z.2 = V → action g z ∈ S) :
    (U,V) ∈ (orbit h).region ↔ (U,V) ∈ S := by
  change (U,V) ∈ saturation S ↔ _
  rw [orbit_iff]
  constructor
  · rintro ⟨g,z,hz,e⟩
    exact e ▸ hV g z hz (congrArg Prod.snd e)
  · intro p
    exact ⟨1,_,p,neutral _⟩

end Window

end
end YMCS.Torus.Vacuum.Comparison
