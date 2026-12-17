-- BEGIN VIBE
open import Cubical.WildCat.FullSub using (⟨_⟩)
-- END VIBE
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

open import Cubical.Data.Unit

open import Cubical.Container.GpdCont

open import Cubical.LU2C.Pseudofunctor 
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero

open import Cubical.WildCat.Functor
open import Cubical.WildCat.Monoidal.Base
open import Cubical.WildCat.Monoidal.Functor.Definition.Structure
open import Cubical.WildCat.Monoidal.Functor.Base
open import Cubical.WildCat.Monoidal.Instances.GpdCont
open import Cubical.WildCat.Monoidal.Instances.GpdEndo ℓ-zero
import Cubical.LU2C.GpdEndo.Constructions ℓ-zero as EC
open import Cubical.WildCat.Functor.Instances.GpdContExtent
import Cubical.WildCat.Monoidal.Functor.Instances.Extent.Tensor as Tensor

module Cubical.WildCat.Monoidal.Functor.Instances.Extent.MStr where

private module GpdContMC = MonoidalWildCat GpdContMonCat
private module GpdEndoMC = MonoidalWildCat GpdEndoMonCat

private module GC where
  open import Cubical.Foundations.Function
  open GpdContMC using () renaming (𝟙 to 𝕀; _⊗_ to _⨾_)
  module _⨾_ = WildFunctor _⨾_
  _⨾₀_ = curry _⨾_.F-ob

open import Cubical.WildCat.Functor.Instances.GpdEndoComp
  using (compWild)
opaque
  -- BEGIN VIBE
  unfolding
  -- END VIBE
    Extent 
    EC.Id
    isMonoidalGpdCont
    compWild

  private module Extent = WildFunctor Extent
  open Extent using () renaming (F-ob to ⟦_⟧)

  open import Prelude.ExtraGpdLaws
  open import Reflection.Reassoc
  open import Cubical.LU2C.Instances.Groupoids ℓ-zero

  -- BEGIN VIBE
  -- TODO: check vibe
  mStr : MonoidalFunctorStr GpdContMC.mStr GpdEndoMC.mStr Extent
  mStr = record where
    F-𝟙 = record where
      fst = record where
        N-ob _ x = tt , λ _ → x
        N-hom f = refl
      snd = GpdEndoTransConv.fromStrict {F = EC.Id} {G = ⟦ GpdContMC.𝟙 ⟧} record where
        N-hom-id = sym (lUnit _)
        N-hom-seq _ _ = lUnit _
    F-⊗ = record where
      N-ob (F , G) = record where
        module F = GpdCont F
        module G = GpdCont G
        -- Flatten a G-shape of F-shapes; its positions are pairs (p , q).
        fst = record where
          N-ob X = Tensor.flatten F.str G.str (⟨ X ⟩)
          N-hom f = refl
        snd = GpdEndoTransConv.fromStrict {F = ⟦ F ⟧ EC.⨾₀ ⟦ G ⟧} {G = ⟦ F GC.⨾₀ G ⟧} record where
          N-hom-id = reassoc!
          N-hom-seq _ _ = reassoc!
      N-hom {x} {y} (α , β) = PseudonatTrans≡ 
        -- TODO: rewrite this ilusti
        {α = GpdEndoMC._⋆_
          (compWild ℓ-zero .WildFunctor.F-hom
            (Extent.F-hom {x .fst} {y .fst} α , Extent.F-hom {x .snd} {y .snd} β))
          (N-ob y)}
        {β = GpdEndoMC._⋆_ (N-ob x)
          (Extent.F-hom (GC._⨾_.F-hom {x} {y} (α , β)))}
        (funExt λ X → refl) 
        λ {X} {Y} f → Tensor.tensor-natural
          (GpdCont.str (x .fst)) (GpdCont.str (x .snd))
          (GpdCont.str (y .fst)) (GpdCont.str (y .snd))
          α β {⟨ X ⟩} {⟨ Y ⟩} f
  -- END VIBE
