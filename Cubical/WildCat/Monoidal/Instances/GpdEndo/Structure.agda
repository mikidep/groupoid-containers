open import Cubical.Foundations.Prelude

module Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure where

open import Cubical.WildCat.Monoidal.Definition.Structure
open import Cubical.WildCat.Functor.Instances.GpdEndoComp
open import Cubical.WildCat.Instances.GpdEndo
open import Cubical.LU2C.GpdEndo.Constructions.Id ℓ-zero

import Cubical.WildCat.Monoidal.Instances.GpdEndo.LUnit ℓ-zero as LUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.RUnit ℓ-zero as RUnit
import Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc ℓ-zero as Assoc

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
