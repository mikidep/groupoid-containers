open import Cubical.Foundations.Prelude

open import Cubical.LU2C.Base

module Cubical.LU2C.Monoidal.IsMonoidal
  {ℓ ℓ' : Level} (M : LU2C ℓ ℓ') where

open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Monoidal.Base

open LU2C M

record IsMonoidalLU2C : Type (ℓ-max ℓ ℓ') where
  field
    isWMon : IsMonoidalWildCat (M .fst)
  open MonoidalWildCat (M .fst , isWMon)
  field

