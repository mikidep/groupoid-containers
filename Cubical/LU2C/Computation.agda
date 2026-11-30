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
  unfolding LU2C.str LU2C.isLU2C foldC
  -- TODO: check vibe
  categoryβ : (x : MkLU2C {a} {b}) → LU2C.str (foldC x) ≡ MkLU2C.str x
  categoryβ x = refl
  -- TODO: check vibe
  categoryη : (C : LU2C a b) →
    foldC record { str = LU2C.str C ; isLU2C = LU2C.isLU2C C } ≡ C
  categoryη C = refl

opaque
  unfolding foldF unfoldF
  -- TODO: check vibe
  functorβ : (x : PseudofunctorΣ C D) → unfoldF (foldF {C = C} {D} x) ≡ x
  functorβ x = refl
  -- TODO: check vibe
  functorη : (F : Pseudofunctor C D) → foldF (unfoldF F) ≡ F
  functorη F = refl

opaque
  unfolding foldT unfoldT
  -- TODO: check vibe
  transβ : {F G : Pseudofunctor C D} (x : PseudonatTransΣ F G) →
    unfoldT (foldT {F = F} {G} x) ≡ x
  transβ x = refl
  -- TODO: check vibe
  transη : {F G : Pseudofunctor C D} (α : PseudonatTrans F G) →
    foldT (unfoldT α) ≡ α
  transη α = refl
-- END VIBE
