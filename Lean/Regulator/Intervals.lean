import GroupSeries

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

/-- A map of anchors in the direction of coarse graining and
a normalized series for each earlier angle. -/
structure Arrow (I X K J : Type*) where
  dest : I → K
  rows : X → Series J
  bound : ∀ i, ‖rows i‖ ≤ 1

namespace Arrow
variable {I X K J L Z : Type*}

def same (I X : Type*) : Arrow I X I X := ⟨id,variableRow,oneRow⟩

def join (P : Arrow I X K J) (Q : Arrow K J L Z) : Arrow I X L Z :=
  ⟨Q.dest ∘ P.dest,fun i => subst (P.rows i) Q.rows,fits _ P.bound _ Q.bound⟩

variable [Fintype I]
def run (P : Arrow I X K J) : (I → Series X) →+ (K → Series J) :=
  group P.dest P.rows P.bound

theorem once (F : I → Series X) (h : ∀ i, trim (F i) = F i) : (same I X).run F = F :=
  diag F h

theorem sequential [Fintype K] (P : Arrow I X K J) (Q : Arrow K J L Z) (F : I → Series X) :
    Q.run (P.run F) = (P.join Q).run F :=
  twice _ _ _ P.bound _ Q.bound F

end Arrow

variable {I X : ℕ → Type*}
abbrev Steps (I X : ℕ → Type*) := ∀ n, Arrow (I n) (X n) (I (n+1)) (X (n+1))
variable (S : Steps I X)

/-- No input on interval maps. They are constructed by composing the
one-step rows. The diagonal is included even for an empty history. -/
def interval (m n : ℕ) (h : m ≤ n) : Arrow (I m) (X m) (I n) (X n) :=
  if e : m = n then e ▸ Arrow.same (I m) (X m)
  else (S m).join (interval (m+1) n (by omega))
termination_by n-m

lemma trivial_interval (n : ℕ) : interval S n n le_rfl = Arrow.same (I n) (X n) := by
  rw [interval,dif_pos rfl]

lemma longer {m n : ℕ} (h : m < n) :
    interval S m n h.le = (S m).join (interval S (m+1) n h) := by
  rw [interval,dif_neg h.ne]

end
end YMCS.AnalyticHistory
