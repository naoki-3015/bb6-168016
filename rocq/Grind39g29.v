(* ================================================================= *)
(* Phase 71: CASCADE71 segments CASCADE71am. *)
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
               Grind39s Grind39g28.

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

Lemma CASCADE71am : forall w,
  hsteps (HB [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 690615539 1 3 (repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)
         (HB [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 26923062600 1 52464894125 ((97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
Proof.
  intro w.
  rewrite S71ram1.
  rewrite S71ram2.
  (* step 765: M pop12 (26232447061,) *)
  apply (pop12 26232447061 [2589186773; 1601251241; 221248228; 27158224; 1360629; 831320; 150379; 91276; 10676; 1391; 225; 48; 5] 690615539 3 ((97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); exact S71ram3.
Qed.

(* CASCADE71an: steps 766-772 of the CASCADE71 chain. *)
