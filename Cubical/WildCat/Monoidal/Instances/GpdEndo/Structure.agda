open import Cubical.Foundations.Prelude

-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure (ℓ : Level) where

open import Cubical.WildCat.Monoidal.Definition.Structure
open import Cubical.WildCat.Functor.Instances.GpdEndoComp ℓ
open import Cubical.WildCat.Instances.GpdEndo ℓ
open import Cubical.LU2C.GpdEndo.Constructions.Id ℓ

import Cubical.WildCat.Monoidal.Instances.GpdEndo.LUnit ℓ as LUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit ℓ as RUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ as Assoc
-- END VIBE

-- BEGIN VIBE
-- TODO: check vibe
MonoidalStrGpdEndo : MonoidalStr GpdEndoWildCat
MonoidalStrGpdEndo = record where
  _⊗_ = compWild
  𝟙 = Id
  open LUnit using (⊗lUnit)
  open RUnit using (⊗rUnit)
  open Assoc using (⊗assoc)
-- END VIBE
