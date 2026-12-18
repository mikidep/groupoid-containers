open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

open import Cubical.Data.Unit

module Cubical.WildCat.Monoidal.Functor.Instances.Extent where

open import Cubical.WildCat.Functor
open import Cubical.WildCat.NaturalTransformation.Base

open import Cubical.LU2C.Pseudofunctor 

open import Cubical.LU2C.Base
open import Cubical.Container.GpdCont
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero

open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Functor.Base
open import Cubical.WildCat.Monoidal.Functor.Definition.IsMonoidal
open import Cubical.WildCat.Monoidal.Instances.GpdCont
open import Cubical.WildCat.Monoidal.Instances.GpdEndo ℓ-zero
import Cubical.LU2C.GpdEndo.Constructions ℓ-zero as EC

import Cubical.WildCat.Functor.Instances.GpdContExtent as WFE

private module GpdContMC = MonoidalWildCat GpdContMonCat
private module GpdEndoMC = MonoidalWildCat GpdEndoMonCat

-- private module Is[Strong]MonComps where
--   opaque
--     unfolding WFE.Extent EC.Id

private module GC where
  open import Cubical.Foundations.Function
  open GpdContMC using () renaming (𝟙 to 𝕀; _⊗_ to _⨾_)
  module _⨾_ = WildFunctor _⨾_
  _⨾₀_ = curry _⨾_.F-ob

open import Cubical.WildCat.Monoidal.Functor.Instances.Extent.MStr

open import Cubical.WildCat.Functor.Instances.GpdEndoComp
  using (compWild)
opaque
  unfolding 
    -- isMonoidalGpdCont
    -- WFE.Extent 
    -- EC.Id
    -- compWild

  private module Extent = WildFunctor WFE.Extent
  open Extent using () renaming (F-ob to ⟦_⟧)

  open import Cubical.WildCat.AsLU2C.Instances
  open import Cubical.LU2C.Instances.Groupoids ℓ-zero
  open import Prelude.ExtraGpdLaws
  open import Reflection.Reassoc
  open import Cubical.Functions.FunExtEquiv

  Extent : StrongMonoidalFunctor GpdContMonCat GpdEndoMonCat
  Extent .fst = WFE.Extent
  -- BEGIN VIBE
  Extent .snd .IsStrongMonoidal.isMonoidal .IsMonoidal.mStr = mStr
  -- END VIBE
  Extent .snd .IsStrongMonoidal.isMonoidal .IsMonoidal.F-⊗lUnit = goal where
    goal : ? 
    goal = makeNatTransPath 
      -- TODO: does Yoneda apply somehow?
      (funExt λ F → PseudonatTrans≡ 
        (funExt₂ λ X x → {!  !}) 
        {! !}
        ) 
      {! !}
  Extent .snd .IsStrongMonoidal.isMonoidal .IsMonoidal.F-⊗rUnit = {! !}
  Extent .snd .IsStrongMonoidal.isMonoidal .IsMonoidal.F-⊗assoc = {! !}
  Extent .snd .IsStrongMonoidal.isIsoF-𝟙 = {! !}
  Extent .snd .IsStrongMonoidal.isIsoF-⊗ = {! !}

-- -- Extent .snd .isMonoidal .mStr .F-⊗ .N-ob (F , G) .snd .N-hom-id {X} =
-- --     sym (▹-∙ {k = F-⊗X} refl refl) 
-- --   where
-- --   F-⊗X = Extent .snd .isMonoidal .mStr .F-⊗ .N-ob (F , G) .fst .N-ob X
-- -- Extent .snd .isMonoidal .mStr .F-⊗ .N-ob (F , G) .snd .N-hom-seq = {! !}
-- -- Extent .snd .isMonoidal .mStr .F-⊗ .N-hom {x = F , G} {y = H , K} (f , g) =
-- --     PseudonatTrans≡ (makeNatTransPath aux₁ {! !})
-- --   where
-- --   open import Cubical.Functions.FunExtEquiv
-- --   aux₁ : {! _ !}
-- --   aux₁ = funExt₂ λ { X (s , v) → {!  !} }
-- -- Extent .snd .isMonoidal .F-⊗lUnit = {! !}
-- -- Extent .snd .isMonoidal .F-⊗rUnit = {! !}
-- -- Extent .snd .isMonoidal .F-⊗assoc = {! !}
-- -- Extent .snd .isIsoF-𝟙 = {! !}
-- -- Extent .snd .isIsoF-⊗ F G .inv' .fst .N-ob X ((s , v) , w) = 
-- --   s , λ p → v p , λ q → w (p , q)
-- -- Extent .snd .isIsoF-⊗ F G .inv' .fst .N-hom = {! !}
-- -- Extent .snd .isIsoF-⊗ F G .inv' .snd = {! !}
-- -- Extent .snd .isIsoF-⊗ F G .sect = {! !}
-- -- Extent .snd .isIsoF-⊗ F G .retr = {! !}
