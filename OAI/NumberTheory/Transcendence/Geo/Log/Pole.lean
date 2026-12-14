module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local

-- Adapted from OpenAI. Only the stalk specialization map and its point are needed.
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace AlgebraicGeometry.Scheme

universe u
variable (X : Scheme.{u}) {x y z : X}

/-- Mathlib's `stalkSpecializes` in our notation. -/
def generizationOs (h : y ⤳ x) : X.Os x →+* X.Os y :=
  (X.presheaf.stalkSpecializes h).hom

lemma ptOs_map_generizationOs (h : y ⤳ x) :
    (X.ptOs x).map (X.generizationOs h) = X.ptOs y := by
  apply pt.ext
  exact SpecMap_stalkSpecializes_fromSpecStalk h

end AlgebraicGeometry.Scheme
