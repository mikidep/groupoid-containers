open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Functor

open import Cubical.LU2C.GpdEndo.Base

module Cubical.LU2C.GpdEndo.Constructions.Id (ℓ : Level)
  where

open GpdEndoConv ℓ

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Instances.Groupoids ℓ

-- BEGIN VIBE
opaque
  unfolding LU2C.str mkLU2C
  -- TODO: check vibe
  Id : GpdEndo ℓ
  Id = mkPseudofunctor {C = HGpd} {HGpd} (idWildFunctor _ , fromStrict record where
    F-IdL f = refl
    F-IdR f = refl
    F-Assoc f g h = refl)
-- END VIBE
