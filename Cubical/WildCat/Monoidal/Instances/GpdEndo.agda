open import Cubical.Foundations.Prelude

module Cubical.WildCat.Monoidal.Instances.GpdEndo (ℓ : Level) where

open import Cubical.WildCat.Instances.GpdEndo ℓ
open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Definition.IsMonoidal
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Structure ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Triangle ℓ
open import Cubical.WildCat.Monoidal.Instances.GpdEndo.Pentagon ℓ

isMonoidalGpdEndo : IsMonoidalWildCat GpdEndoWildCat
isMonoidalGpdEndo = record where
  mStr = MonoidalStrGpdEndo
  ⊗triangle = triangle
  ⊗pentagon = pentagon

GpdEndoMonCat : MonoidalWildCat _ _
GpdEndoMonCat = foldMC (GpdEndoWildCat , isMonoidalGpdEndo)

