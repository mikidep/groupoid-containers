module Cubical.WildCat.Monoidal.Instances.GpdEndo where

open import Cubical.WildCat.Instances.GpdEndo
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Triangle
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon

open IsMonoidalWildCat

-- BEGIN VIBE
opaque
  -- TODO: check vibe
  isMonoidalGpdEndo : IsMonoidalWildCat GpdEndoWildCat
  isMonoidalGpdEndo .mStr = MonoidalStrGpdEndo
  isMonoidalGpdEndo .⊗triangle = triangle
  isMonoidalGpdEndo .⊗pentagon = pentagon
-- END VIBE
