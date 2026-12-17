-- BEGIN VIBE
open import Cubical.WildCat.Instances.Types using (TypeCat)
open import Cubical.WildCat.FullSub using (⟨_⟩)
-- END VIBE
open import Cubical.Foundations.Prelude

open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Container.Base using (CMor; CMor′)
open import Cubical.Container.GpdCont

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.Pseudofunctor.Instances.Extent 
open import Cubical.LU2C.Instances.Groupoids ℓ-zero

open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Functions.FunExtEquiv
open import Cubical.WildCat.AsLU2C.Instances
-- BEGIN VIBE
open NotWC (TypeCat ℓ-zero)
-- END VIBE

module Cubical.LU2C.Pseudofunctor.Instances.Extent.FullyFaithful
  {F G : GpdCont} 
  where

private module F = GpdCont F
private module G = GpdCont G
open F using (S; P)
open G using () renaming 
  ( S to S′
  ; P to P′
  )

open Pseudofunctor Extent using () renaming
  ( F₀ to ⟦_⟧
  ; F₁ to Ext₁
  )


opaque
  -- BEGIN VIBE
  unfolding LU2C.str GpdCont.isGpdCont
  -- END VIBE
    Extent
    PseudonatTrans≡

  ⟦F⟧ ⟦G⟧ : GpdEndo
  ⟦F⟧ = ⟦ F ⟧
  ⟦G⟧ = ⟦ G ⟧

  private module ⟦F⟧ = GpdEndo ⟦F⟧
  private module ⟦G⟧ = GpdEndo ⟦G⟧

  open ⟦F⟧ using () renaming
    ( F₀ to ⟦F⟧₀
    ; F₁ to ⟦F⟧₁
    )
  open ⟦G⟧ using () renaming
    ( F₀ to ⟦G⟧₀
    ; F₁ to ⟦G⟧₁
    )

  Ext₁⁻ : GpdEndoTrans ⟦F⟧ ⟦G⟧ → F ⇒ G
  Ext₁⁻ α = CMor′ goal
    where
    open GpdEndoTrans α using () renaming
      (N-ob to α₀)
    米→ :
      (A : hGpd)
      → (∀ (X : hGpd) → (HGpd [ A , X ]) → ⟨ ⟦G⟧₀ X ⟩)
      → ⟨ ⟦G⟧₀ A ⟩
    米→ A nat = nat A (idfun _)
    goal : ∀ (s : S) → Σ S′ (λ σs → P′ σs → P s)
    goal s = 米→ 
      (P s , F.isGpdP) λ X Ps→X → α₀ X (s , Ps→X)
      -- TODO: look into this

  -- Because opaque does not unfold in types
  FullyFaithfulIso-stmt : Type₁
  FullyFaithfulIso-stmt = isIso (Ext₁ {F} {G})

  isIso-Ext₁ : FullyFaithfulIso-stmt
  isIso-Ext₁ .fst = Ext₁⁻
  isIso-Ext₁ .snd .fst α = PseudonatTrans≡ 
    (funExt₂ λ { X (s , px) → sym (α□ px ≡$ (s , idfun _)) }) 
    λ {X} {Y} f → funExtSquare λ x → let
      s , px = x
      αPs = α₀ (P s , F.isGpdP)
      s,id = s , idfun (P s)
      goal' : Square
        (⟦F⟧₁ {x = P s , F.isGpdP} px ◃ α□ f)
        refl -- αPs ⋆ ⟦G⟧₁ (px ⋆ f)
        (α□ (px ⋆ f))
        (α□ px ▹ ⟦G⟧₁ f)
      goal' = N-hom-seq-superstrict px f
      goal = funExtSquare⁻ goal' s,id
      in symP goal
    where
    -- BEGIN VIBE
    open import Cubical.WildCat.Base hiding (_[_,_])
    -- END VIBE
    open import Prelude.Square
    module α = GpdEndoTrans α
    open α using () renaming
      ( N-ob to α₀
      ; N-hom to α□
      )
    -- TODO: We will generalise, we must generalise
    N-hom-seq-superstrict : ∀ {x y z} 
      -- BEGIN VIBE
      (f : HGpd [ x , y ])
      (g : HGpd [ y , z ])
      -- END VIBE
      → Square
        (⟦F⟧₁ f ◃ α□ {y = z} g)
        (refl {x = α₀ x ⋆ ⟦G⟧₁ (f ⋆ g)})
        (α□ (f ⋆ g))
        (α□ {y = y} f ▹ ⟦G⟧₁ g)
    N-hom-seq-superstrict {x} {y} {z} f g = compPath→Square goal where 
      goal : 
        α□ (f ⋆ g) ∙ refl
        ≡ ⟦F⟧₁ f ◃ α□ {y = z} g ∙ α□ {x} {y} f ▹ ⟦G⟧₁ g 
      goal = α.N-hom-seq f g ∙ sym (lUnit _) 

  isIso-Ext₁ .snd .snd (CMor σ π) = refl

  FullyFaithful-stmt : Type₁
  FullyFaithful-stmt = isEquiv (Ext₁ {F} {G})

  Ext₁-equiv : FullyFaithful-stmt
  Ext₁-equiv = isIsoToIsEquiv isIso-Ext₁
