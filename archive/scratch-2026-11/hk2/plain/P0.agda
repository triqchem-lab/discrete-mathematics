module P0 where
data Trit : Set where
  T0 T1 T2 : Trit

p1 : {A : Set} -> (A -> A) -> A -> A
p1 f x = f x

p1b : {A : Set} (f : A -> A) (x : A) -> A
p1b f x = f x
