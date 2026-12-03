(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78po. *)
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
               Grind46e392 Grind46e444 Grind46g278.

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

Lemma CASCADE78po : forall w,
  hsteps (HB [1236684277; 155151594; 37326663; 20102367; 7679103; 4314691; 1651427; 839790; 80508; 3777; 2214; 266; 40; 14; 5] 2401043703 1 1412820270 ((1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [1236684277; 155151594; 37326663; 20102367; 7679103; 4314691; 1651427; 839790; 80508; 3777; 2214; 266; 40; 14; 5] 2401043704 1 1412820271 (repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 11251: P POP *)
  rewrite NUM78X1637.
  rewrite NUM78X1638.
  apply (sPOP1 [1236684277; 155151594; 37326663; 20102367; 7679103; 4314691; 1651427; 839790; 80508; 3777; 2214; 266; 40; 14; 5] 2401043703 1412820270 (repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78pp: steps 11252-11252 of the CASCADE78 chain. *)
