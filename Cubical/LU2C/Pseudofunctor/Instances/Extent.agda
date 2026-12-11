open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Container.GpdCont

open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.Instances.GpdCont
open import Cubical.LU2C.Instances.GpdEndo ℓ-zero

import Cubical.WildCat.Functor.Instances.GpdContExtent as W

module Cubical.LU2C.Pseudofunctor.Instances.Extent where

open import Cubical.WildCat.Instances.GpdEndo using
  ( gpdEndo-id-left
  ; gpdEndo-id-right
  ; gpdEndo-associative
  )
opaque
  unfolding W.Extent
    gpdEndo-id-left
    gpdEndo-id-right
    gpdEndo-associative
    PseudonatTrans≡

  open import Cubical.Foundations.Path
  open import Prelude.Square

  Extent : Pseudofunctor GpdContLU2C GpdEndoLU2C
  Extent = foldF record where
    fst = W.Extent
    snd = record where
      F-IdL α = PathP→compPathL
        (PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl))
      F-IdR α = PathP→compPathL
        (PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl))
      F-Assoc α β γ = 
        PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl)

