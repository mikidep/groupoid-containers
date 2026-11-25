-- BEGIN VIBE
module Cubical.LU2C.Computation where

open import Cubical.Foundations.Prelude
open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base

private variable
  a b c d : Level
  C : LU2C a b
  D : LU2C c d

opaque
  unfolding LU2C.str LU2C.isLU2C mkLU2C
  -- TODO: check vibe
  categoryβ : (x : MkLU2C {a} {b}) → LU2C.str (mkLU2C x) ≡ MkLU2C.str x
  categoryβ x = refl
  -- TODO: check vibe
  categoryη : (C : LU2C a b) →
    mkLU2C record { str = LU2C.str C ; isLU2C = LU2C.isLU2C C } ≡ C
  categoryη C = refl

opaque
  unfolding mkPseudofunctor functorParts
  -- TODO: check vibe
  functorβ : (x : FunctorParts C D) → functorParts (mkPseudofunctor {C = C} {D} x) ≡ x
  functorβ x = refl
  -- TODO: check vibe
  functorη : (F : Pseudofunctor C D) → mkPseudofunctor (functorParts F) ≡ F
  functorη F = refl

opaque
  unfolding mkPseudonatTrans transParts
  -- TODO: check vibe
  transβ : {F G : Pseudofunctor C D} (x : TransParts F G) →
    transParts (mkPseudonatTrans {F = F} {G} x) ≡ x
  transβ x = refl
  -- TODO: check vibe
  transη : {F G : Pseudofunctor C D} (α : PseudonatTrans F G) →
    mkPseudonatTrans (transParts α) ≡ α
  transη α = refl
-- END VIBE
