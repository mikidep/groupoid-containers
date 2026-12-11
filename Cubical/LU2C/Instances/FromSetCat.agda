open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor
open import Cubical.WildCat.Instances.NonWild
open import Cubical.WildCat.Functor

open import Cubical.Foundations.HLevels

module Cubical.LU2C.Instances.FromSetCat
  {ℓ ℓ' : Level} (C : Category ℓ ℓ') where

open LU2C
open Category
open IsLU2C

AsLU2C : LU2C ℓ ℓ'
AsLU2C = foldC record where
  fst = AsWildCat C
  snd = record where
    triangle _ _ = C .isSetHom _ _ _ _
    pentagon _ _ _ _ = C .isSetHom _ _ _ _
    isGpdHom = isSet→isGroupoid (C .isSetHom)

