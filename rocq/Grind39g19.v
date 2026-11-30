(* ================================================================= *)
(* Phase 71: CASCADE71 segments CASCADE71ac. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind39s Grind39g18.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE71ac : forall w,
  hsteps (HB [1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1800899 1 3 (repeat (1, 2) 25357325 ++ (79000139, 2) :: (1, 1) :: repeat (1, 2) 170533574 ++ (226818869, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)
         (HB [1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 27158224 1 50714653 ((79000139, 2) :: (1, 1) :: repeat (1, 2) 170533574 ++ (226818869, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
Proof.
  intro w.
  rewrite S71rac1.
  rewrite S71rac2.
  (* step 739: M pop12 (25357325,) *)
  apply (pop12 25357325 [1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 1800899 3 ((79000139, 2) :: (1, 1) :: repeat (1, 2) 170533574 ++ (226818869, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); exact S71rac3.
Qed.

(* CASCADE71ad: steps 740-745 of the CASCADE71 chain. *)
