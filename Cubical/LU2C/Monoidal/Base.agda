open import Cubical.Foundations.Prelude

open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.LU2C.Base

module Cubical.LU2C.Monoidal.Base where

module _ {ℓ ℓ' : Level} 
  (M : LU2C ℓ ℓ') 
  (isMon : IsMonoidalWildCat (M .str)) where
  
