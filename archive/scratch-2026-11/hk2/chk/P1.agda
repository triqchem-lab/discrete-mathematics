{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module P1 where
p1 : {A : Set} -> (A -> A) -> A -> A
p1 f x = f x
