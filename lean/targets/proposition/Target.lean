import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-- The sum of the actual eigenspaces of left multiplication indexed by `s`. -/
def AxialSimplicity.eigenspaceSum {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (a : A) (s : Set F) : Submodule F A :=
  ⨆ t : s, Module.End.eigenspace (L a) (t : F)

/-- Definitions 2.2–2.4. The allowed fusion values are taken inside the spectrum `s`. -/
def AxialSimplicity.IsPrimitiveAxis {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (s : Set F) (fusion : F → F → Set F) (a : A) : Prop :=
  a ≠ 0 ∧ L a a = a ∧ Module.End.eigenspace (L a) 1 = Submodule.span F {a} ∧
    AxialSimplicity.eigenspaceSum L a s = ⊤ ∧
    ∀ r ∈ s, ∀ t ∈ s, ∀ x ∈ Module.End.eigenspace (L a) r,
      ∀ y ∈ Module.End.eigenspace (L a) t,
        L x y ∈ AxialSimplicity.eigenspaceSum L a (s ∩ fusion r t)

/-- Definition 2.5. Generation uses multiplication-closed subspaces. -/
def AxialSimplicity.Generates {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (X : Set A) : Prop :=
  ∀ S : Submodule F A, X ⊆ S → (∀ x ∈ S, ∀ y ∈ S, L x y ∈ S) → S = ⊤

/-- Simplicity for a commutative nonassociative algebra with nonzero product. -/
def AxialSimplicity.IsSimple {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) : Prop :=
  (∃ x y, L x y ≠ 0) ∧
    ∀ I : Submodule F A, (∀ a x, x ∈ I → L a x ∈ I) → I = ⊥ ∨ I = ⊤

/-- Definition 3.16. Lie generation uses the chosen axes in both slots. -/
def AxialSimplicity.innerLie {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (X : Set A) :
    letI : LieRing (Module.End F A) := LieRing.ofAssociativeRing
    LieSubalgebra F (Module.End F A) := by
  letI : LieRing (Module.End F A) := LieRing.ofAssociativeRing
  exact LieSubalgebra.lieSpan F (Module.End F A) {D | ∃ a ∈ X, ∃ b ∈ X, D = ⁅L a, L b⁆}

/-- Problem 3.20, first sentence, in arXiv:2606.30048v1. -/
def wishpool_target_prop : Prop :=
  ∀ (F A : Type) [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (s : Set F) (fusion : F → F → Set F) (X : Set A),
    1 ∈ s → (∀ a b, L a b = L b a) →
    (∀ a ∈ X, AxialSimplicity.IsPrimitiveAxis L s fusion a) →
    AxialSimplicity.Generates L X → AxialSimplicity.IsSimple L →
    LieAlgebra.IsSimple F (AxialSimplicity.innerLie L X)
