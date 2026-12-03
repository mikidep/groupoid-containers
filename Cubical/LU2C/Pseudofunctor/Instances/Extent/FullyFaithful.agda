open import Cubical.Foundations.Prelude

open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism

open import Cubical.Container.Base using (CMor′)
open import Cubical.Container.GpdCont

open import Cubical.LU2C.Base
open import Cubical.LU2C.Pseudofunctor
open import Cubical.LU2C.Pseudofunctor.NatTrans.Path
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.Pseudofunctor.Instances.Extent 
open import Cubical.LU2C.Instances.Groupoids ℓ-zero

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

private
  hGpd = hGroupoid ℓ-zero
  ⟨_⟩ = fst

opaque
  unfolding foldC foldEF foldGC foldET
    ExtentComps.⟦_⟧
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
  FullyFaithful-stmt : Type₁
  FullyFaithful-stmt = isIso (Ext₁ {F} {G})

  open import Cubical.Data.Sigma

  isIso-Ext₁ : FullyFaithful-stmt
  isIso-Ext₁ .fst = Ext₁⁻
  isIso-Ext₁ .snd .fst α = PseudonatTrans≡ 
    (funExt₂ λ {
      X (s , px) → sym (α□ px ≡$ (s , idfun _))
    }) 
    λ {X} {Y} f → funExtSquare λ x → let
      s , px = x
      αPs = α₀ (P s , F.isGpdP)
      s,id = s , idfun (P s)
      goal : Square
        -- (cong (⟦G⟧₁ px) (α□ f ≡$ s,id))
        (α□ f ≡$ (s , px))
        (refl {x = ⟦G⟧₁ {isx = F.isGpdP} (px » f) (αPs s,id)})
        (α□ (px » f) ≡$ s,id)
        (cong (⟦G⟧₁ f) (α□ px ≡$ s,id))
      goal = ?
      in symP goal
        
    where
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Path
    open import Cubical.Functions.FunExtEquiv
    open import Cubical.WildCat.AsLU2C.Instances
    open NotHGpd
    open import Prelude.Square
    open import Prelude.Utils
    open GpdEndoTrans α using () renaming
      ( N-ob to α₀
      ; N-hom to α□
      )
  isIso-Ext₁ .snd .snd = {! !}


