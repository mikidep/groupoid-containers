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
-- BEGIN VIBE
open import Cubical.WildCat.Functor using (WildFunctor; WildNatTrans)
private module E = WildFunctor W.Extent
opaque
  unfolding W.Extent
    gpdEndo-id-left
    gpdEndo-id-right
    gpdEndo-associative
    PseudonatTrans≡

  open import Cubical.Foundations.Path
  open import Prelude.Square

  -- TODO: check vibe
  Extent : Pseudofunctor GpdContLU2C GpdEndoLU2C
  Extent = record where
    fst = W.Extent
    snd = record where
      F-IdL α = PathP→compPathL
        (PseudonatTrans□ λ i j X x → Σ.fst (E.F-hom α) .WildNatTrans.N-ob X x)
      F-IdR α = PathP→compPathL
        (PseudonatTrans□ λ i j X x → Σ.fst (E.F-hom α) .WildNatTrans.N-ob X x)
      F-Assoc α β γ =
        PseudonatTrans□ (funExtSquare λ X → funExtSquare λ x → refl)
-- END VIBE
