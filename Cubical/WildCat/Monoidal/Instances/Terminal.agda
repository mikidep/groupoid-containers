open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit

open import Cubical.WildCat.Base
open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base
open import Cubical.WildCat.Product 
open import Cubical.Data.Sigma hiding (_×_)

module Cubical.WildCat.Monoidal.Instances.Terminal where

open WildCat

Terminal : WildCat ℓ-zero ℓ-zero
Terminal .ob = Unit
Terminal .Hom[_,_] _ _ = Unit
Terminal .id = tt
Terminal ._⋆_ _ _ = tt
Terminal .⋆IdL _ = refl
Terminal .⋆IdR _ = refl
Terminal .⋆Assoc _ _ _ = refl

open WildFunctor
open WildNatTrans
open WildNatIso
open wildIsIso

isMonoidalTerminal : IsMonoidalWildCat Terminal
isMonoidalTerminal = record where
  mStr = record where
    _⊗_ = record where
      F-ob _ = _
      F-hom _ = _
      F-id = refl
      F-seq _ _ = refl
    𝟙 = _
    ⊗assoc = record where
      trans = record where
        N-ob _ = _
        N-hom _ = refl
      isIs _ = record where
        inv' = _
        sect = refl
        retr = refl
    ⊗lUnit = record where
      trans = record where
        N-ob _ = _
        N-hom _ = refl
      isIs _ = record where
        inv' = _
        sect = refl
        retr = refl
    ⊗rUnit = record where
      trans = record where
        N-ob _ = _
        N-hom _ = refl
      isIs _ = record where
        inv' = _
        sect = refl
        retr = refl
  ⊗triangle = makeNatTransPath refl λ _ → refl
  ⊗pentagon = makeNatTransPath refl λ _ → refl

MonoidalTerminal : MonoidalWildCat _ _
MonoidalTerminal = foldMC (Terminal , isMonoidalTerminal)
